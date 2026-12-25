/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Equivalence
public import TauCeti.ModelTheory.LanguageMap
import Mathlib.ModelTheory.Types
import TauCeti.ModelTheory.Syntax
import scripts.DocRoles

set_option doc.verso true

/-!
# Entailment and completeness of first-order theories along language maps

Additions to Mathlib's {module}`Mathlib.ModelTheory.Satisfiability` describing how semantic
entailment
({name (full := FirstOrder.Language.Theory.ModelsBoundedFormula)}`Theory.ModelsBoundedFormula`,
written {forward_lean}`T ⊨ᵇ φ`) and theory completeness
({name (full := FirstOrder.Language.Theory.IsComplete)}`Theory.IsComplete`) behave under language
homomorphisms and language equivalences across arbitrary universes.

Any language homomorphism {forward_lean (ns := FirstOrder.Language)}`(g : L →ᴸ L')` pushes semantic
entailment forward ({forward}`FirstOrder.Language.Theory.ModelsBoundedFormula.onTheory`): any model
of $`\operatorname{onTheory}(g, T)` restricts along
{name}`FirstOrder.Language.Theory.ModelType.reduct` of $`g` to a model of $`T`. When $`g` is
injective, {name}`FirstOrder.Language.Theory.ModelType.defaultExpansion` of $`g` expands every
nonempty model of $`T` to a model of $`\operatorname{onTheory}(g, T)`, so $`g` also reflects
entailment ({forward}`FirstOrder.Language.Theory.modelsBoundedFormula_onTheory_iff`,
{forward}`FirstOrder.Language.Theory.models_onSentence_onTheory_iff`) and reflects completeness
({forward}`FirstOrder.Language.Theory.IsComplete.of_onTheory`). Along a language equivalence
{forward_lean (ns := FirstOrder.Language)}`(e : L ≃ᴸ L')`,
{name}`FirstOrder.Language.LEquiv.onSentence` of $`e` is surjective on sentences as well, so
satisfiability, entailment and completeness are preserved and reflected
({forward}`FirstOrder.Language.LEquiv.isSatisfiable_onTheory_iff`,
{forward}`FirstOrder.Language.LEquiv.modelsBoundedFormula_onTheory_iff`,
{forward}`FirstOrder.Language.LEquiv.isComplete_onTheory_iff`).

The file also states the compactness theorem for formulas with free variables
({forward}`FirstOrder.Language.Theory.exists_modelType_forall_realize_of_finset`): a set of formulas
of which every finite subset is realized at some assignment in a model of $`T` is realized, as a
whole, at a single assignment in a single model of $`T`. Its corollary
{forward}`FirstOrder.Language.Theory.exists_modelType_forall_realize_insert` adds one formula to a
set given through the finite conjunctions of its subsets, and
{forward}`FirstOrder.Language.Theory.exists_realize_and_not_realize_of_not_imp` produces a
countermodel to a failed implication modulo $`T`.

## Main results

* {forward}`FirstOrder.Language.Theory.ModelsBoundedFormula.onTheory` and
  {forward}`FirstOrder.Language.Theory.modelsBoundedFormula_onTheory_iff`: entailment is preserved
  by every language map and reflected by injective ones, across arbitrary universes.
* {forward}`FirstOrder.Language.Theory.IsComplete.of_onTheory` and
  {forward}`FirstOrder.Language.LEquiv.isComplete_onTheory_iff`: completeness is reflected by
  injective language maps and invariant under language equivalences.
* {forward}`FirstOrder.Language.Theory.exists_modelType_forall_realize_of_finset` and
  {forward}`FirstOrder.Language.Theory.exists_modelType_forall_realize_insert`: compactness for sets
  of formulas with free variables.
* {forward}`FirstOrder.Language.Theory.exists_realize_and_not_realize_of_not_imp`: a failed
  implication modulo $`T` has a countermodel.
-/

public section

universe u v u' v' w w'

namespace FirstOrder.Language

namespace Theory

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {T : L.Theory} {α : Type w} {n : ℕ}

/-- *Language maps preserve semantic entailment.* If {lean}`T ⊨ᵇ φ`, then {lean}`g.onTheory T`
models {lean}`g.onBoundedFormula φ` for every language map {lean}`g : L →ᴸ L'`, across arbitrary
universes. -/
theorem ModelsBoundedFormula.onTheory {φ : L.BoundedFormula α n} (h : T ⊨ᵇ φ) (g : L →ᴸ L') :
    g.onTheory T ⊨ᵇ g.onBoundedFormula φ := by
  intro M v xs
  let : L.Structure M := g.reduct M
  have : M ⊨ T := (g.onTheory_model T).1 M.is_model
  exact (g.realize_onBoundedFormula φ).2 (h.realize_boundedFormula M)

/-- *Language maps preserve sentence entailment.* If {lean}`T ⊨ᵇ φ` for a sentence {lean}`φ`, then
{lean}`g.onTheory T ⊨ᵇ g.onSentence φ`. -/
theorem ModelsBoundedFormula.onSentence {φ : L.Sentence} (h : T ⊨ᵇ φ) (g : L →ᴸ L') :
    g.onTheory T ⊨ᵇ g.onSentence φ :=
  h.onTheory g

/-- *Injective language maps preserve and reflect semantic entailment.* For an injective language
map {lean}`g : L →ᴸ L'`, {lean}`g.onTheory T` models {lean}`g.onBoundedFormula φ` if and only if
{lean}`T` models {lean}`φ`. -/
theorem modelsBoundedFormula_onTheory_iff {g : L →ᴸ L'} (hg : g.Injective)
    {φ : L.BoundedFormula α n} :
    g.onTheory T ⊨ᵇ g.onBoundedFormula φ ↔ T ⊨ᵇ φ := by
  classical
  refine ⟨fun h M v xs => ?_, fun h => h.onTheory g⟩
  have : Inhabited M := Classical.inhabited_of_nonempty'
  let : L'.Structure M := g.defaultExpansion M
  have : g.IsExpansionOn M := hg.isExpansionOn_default M
  have : M ⊨ g.onTheory T := (g.onTheory_model T).2 M.is_model
  exact (g.realize_onBoundedFormula φ).1 (h.realize_boundedFormula M)

/-- *Injective language maps preserve and reflect sentence entailment.* -/
theorem models_onSentence_onTheory_iff {g : L →ᴸ L'} (hg : g.Injective) {φ : L.Sentence} :
    g.onTheory T ⊨ᵇ g.onSentence φ ↔ T ⊨ᵇ φ :=
  modelsBoundedFormula_onTheory_iff hg

/-- *Injective language maps reflect completeness.* If {lean}`g : L →ᴸ L'` is injective and
{lean}`g.onTheory T` is complete, then {lean}`T` is complete. -/
theorem IsComplete.of_onTheory {g : L →ᴸ L'} (hg : g.Injective) (h : (g.onTheory T).IsComplete) :
    T.IsComplete := by
  refine ⟨isSatisfiable_of_isSatisfiable_onTheory g h.1, fun φ => ?_⟩
  rcases h.2 (g.onSentence φ) with hφ | hφ
  · exact .inl ((models_onSentence_onTheory_iff hg).1 hφ)
  · rw [← LHom.onSentence_not] at hφ
    exact .inr ((models_onSentence_onTheory_iff hg).1 hφ)

/-- *Compactness for formulas with free variables.* If every finite subset of a set {lean}`Φ` of
formulas is realized at some assignment in some model of {lean}`T`, then all of {lean}`Φ` is
realized at a single assignment in a single model of {lean}`T`. -/
theorem exists_modelType_forall_realize_of_finset (Φ : Set (L.Formula α))
    (h : ∀ s : Finset (L.Formula α), ↑s ⊆ Φ →
      ∃ (M : ModelType.{u, v, w'} T) (x : α → M), ∀ φ ∈ s, φ.Realize x) :
    ∃ (M : ModelType.{u, v, max u v w} T) (x : α → M), ∀ φ ∈ Φ, φ.Realize x := by
  classical
  -- Name the variables by constants: `Φ` becomes a set of `L[[α]]`-sentences, and an assignment
  -- realizing `Φ` in a model of `T` is a complete type over `T` containing those sentences.
  let S : L[[α]].Theory := Formula.equivSentence '' Φ
  have hS : ((L.lhomWithConstants α).onTheory T ∪ S).IsSatisfiable := by
    refine isSatisfiable_iff_isFinitelySatisfiable.2 fun T₀ hT₀ => ?_
    obtain ⟨M, x, hx⟩ := h ((T₀.image Formula.equivSentence.symm).filter (· ∈ Φ)) fun φ hφ =>
      (Finset.mem_filter.1 hφ).2
    refine (T.typeOf x).isMaximal.1.mono fun σ hσ => ?_
    rcases hT₀ hσ with hσT | ⟨φ, hφ, rfl⟩
    · exact (T.typeOf x).subset hσT
    · refine CompleteType.formula_mem_typeOf.2 (hx φ (Finset.mem_filter.2 ⟨?_, hφ⟩))
      exact Finset.mem_image.2 ⟨_, hσ, Formula.equivSentence.symm_apply_apply φ⟩
  obtain ⟨p, hp⟩ : {p : T.CompleteType α | S ⊆ ↑p}.Nonempty :=
    Set.ne_empty_iff_nonempty.1 fun h => (CompleteType.setOfPred_subset_eq_empty_iff S).1 h hS
  obtain ⟨M, x, hx⟩ := exists_modelType_is_realized_in T p
  exact ⟨M, x, fun φ hφ => CompleteType.formula_mem_typeOf.1 (hx ▸ hp ⟨φ, hφ, rfl⟩)⟩

/-- If {lean}`φ` does not imply {lean}`ψ` over {lean}`T`, then some tuple in a model of {lean}`T`
satisfies {lean}`φ` but not {lean}`ψ`. -/
theorem exists_realize_and_not_realize_of_not_imp {φ ψ : L.Formula α} (h : ¬φ ⟹[T] ψ) :
    ∃ (M : ModelType.{u, v, max u v w} T) (x : α → M), φ.Realize x ∧ ¬ψ.Realize x := by
  simpa [Theory.Imp, models_formula_iff, Formula.realize_imp] using h

/-- *Compactness for {lean}`insert χ Γ`.* If {lean}`χ` is realized in a model of {lean}`T` together
with the conjunction of each finite subset of {lean}`Γ`, then {lean}`χ` and all of {lean}`Γ` are
realized at one tuple in one model of {lean}`T`. -/
theorem exists_modelType_forall_realize_insert (χ : L.Formula α) (Γ : Set (L.Formula α))
    (h : ∀ s : Finset (L.Formula α), ↑s ⊆ Γ → ∃ (M : ModelType.{u, v, w'} T) (x : α → M),
      χ.Realize x ∧ (Formula.iInf fun ψ : s => (ψ : L.Formula α)).Realize x) :
    ∃ (M : ModelType.{u, v, max u v w} T) (x : α → M), ∀ ψ ∈ insert χ Γ, ψ.Realize x := by
  classical
  refine exists_modelType_forall_realize_of_finset (insert χ Γ) fun s hs => ?_
  obtain ⟨M, x, hχ, hΓ⟩ := h (s.filter (· ∈ Γ)) fun ψ hψ => (Finset.mem_filter.1 hψ).2
  refine ⟨M, x, fun ψ hψ => ?_⟩
  rcases hs hψ with rfl | hψΓ
  · exact hχ
  · exact Formula.realize_iInf.1 hΓ ⟨ψ, Finset.mem_filter.2 ⟨hψ, hψΓ⟩⟩

end Theory

namespace LEquiv

variable {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L')
  {T : L.Theory} {α : Type w} {n : ℕ}

/-- A language equivalence preserves and reflects satisfiability of first-order theories. -/
@[simp]
theorem isSatisfiable_onTheory_iff : (e.toLHom.onTheory T).IsSatisfiable ↔ T.IsSatisfiable :=
  Theory.isSatisfiable_onTheory_iff e.toLHom_injective

/-- A language equivalence preserves and reflects semantic entailment of bounded formulas. -/
@[simp]
theorem modelsBoundedFormula_onTheory_iff {φ : L.BoundedFormula α n} :
    e.toLHom.onTheory T ⊨ᵇ e.toLHom.onBoundedFormula φ ↔ T ⊨ᵇ φ :=
  Theory.modelsBoundedFormula_onTheory_iff e.toLHom_injective

/-- A language equivalence preserves and reflects semantic entailment of sentences. -/
@[simp]
theorem models_onSentence_onTheory_iff {φ : L.Sentence} :
    e.toLHom.onTheory T ⊨ᵇ e.toLHom.onSentence φ ↔ T ⊨ᵇ φ :=
  Theory.models_onSentence_onTheory_iff e.toLHom_injective

/-- *Completeness along a language equivalence.* The image of a first-order theory along a
language equivalence is complete if and only if the theory is complete. -/
@[simp]
theorem isComplete_onTheory_iff : (e.toLHom.onTheory T).IsComplete ↔ T.IsComplete := by
  refine ⟨fun h => h.of_onTheory e.toLHom_injective, fun ⟨hsat, hdec⟩ => ?_⟩
  refine ⟨e.isSatisfiable_onTheory_iff.2 hsat, fun ψ => ?_⟩
  obtain ⟨φ, rfl⟩ := e.onSentence.surjective ψ
  exact (hdec φ).imp e.models_onSentence_onTheory_iff.2 e.models_onSentence_onTheory_iff.2

end LEquiv

end FirstOrder.Language
