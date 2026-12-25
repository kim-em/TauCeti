/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Graph
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Satisfaction probabilities of graph sentences in binomial random graphs

For a sentence $`\varphi` of the first-order language of graphs,
{forward_lean}`TauCeti.sentenceProbability n p φ` is the probability $`\Pr(G(n, p) \models \varphi)`
that the binomial random graph on {forward_lean}`Fin n` with edge probability $`p` satisfies
$`\varphi`, where a graph $`G` is read as a structure through {name}`SimpleGraph.structure` of $`G`.
This file gives its real and $`\mathbb{R}\ge0\infty` forms, its bounds in $`[0, 1]`, and its values
on negations, {lean}`(⊤ : FirstOrder.Language.graph.Sentence)`,
{lean}`(⊥ : FirstOrder.Language.graph.Sentence)`, and disjunctions and conjunctions.

## Main definitions

* {forward_lean}`TauCeti.sentenceProbability n p φ`: the probability that $`G(n, p)` satisfies
  $`\varphi`.

## Main results

* {forward}`TauCeti.ofReal_sentenceProbability`: the $`\mathbb{R}\ge0\infty`-valued form.
* {forward}`TauCeti.sentenceProbability_not`: a negation holds with the complementary probability.
* {forward}`TauCeti.sentenceProbability_sup_add_inf`: inclusion–exclusion for $`\varphi \sqcup \psi`
  and $`\varphi \sqcap \psi`.
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory ProbabilityTheory unitInterval SimpleGraph

namespace TauCeti

variable {n : ℕ} {p : I} {φ ψ : Language.graph.Sentence}

/-- The probability $`\Pr(G(n, p) \models \varphi)` that the binomial random graph on {lean}`Fin n`
with edge probability {lean}`p` satisfies the graph sentence {lean}`φ`. -/
noncomputable def sentenceProbability (n : ℕ) (p : I) (φ : Language.graph.Sentence) : ℝ :=
  G(Fin n, p).real {G | @Sentence.Realize Language.graph (Fin n) G.structure φ}

theorem sentenceProbability_def (n : ℕ) (p : I) (φ : Language.graph.Sentence) :
    sentenceProbability n p φ =
      G(Fin n, p).real {G | @Sentence.Realize Language.graph (Fin n) G.structure φ} :=
  (rfl)

/-- The $`\mathbb{R}\ge0\infty`-valued form of {name}`TauCeti.sentenceProbability`. -/
theorem ofReal_sentenceProbability (n : ℕ) (p : I) (φ : Language.graph.Sentence) :
    ENNReal.ofReal (sentenceProbability n p φ) =
      G(Fin n, p) {G | @Sentence.Realize Language.graph (Fin n) G.structure φ} :=
  ofReal_measureReal

@[simp]
theorem sentenceProbability_nonneg : 0 ≤ sentenceProbability n p φ :=
  measureReal_nonneg

@[simp]
theorem sentenceProbability_le_one : sentenceProbability n p φ ≤ 1 :=
  measureReal_le_one

/-- The negation of a sentence holds with the complementary probability. -/
@[simp]
theorem sentenceProbability_not :
    sentenceProbability n p φ.not = 1 - sentenceProbability n p φ := by
  simp only [sentenceProbability_def, Sentence.realize_not, ← Set.compl_ofPred]
  exact probReal_compl_eq_one_sub (Set.toFinite _).measurableSet

@[simp]
theorem sentenceProbability_top : sentenceProbability n p ⊤ = 1 := by
  simp [sentenceProbability_def]

@[simp]
theorem sentenceProbability_bot : sentenceProbability n p ⊥ = 0 := by
  simp [sentenceProbability_def]

/-- Inclusion–exclusion for the satisfaction probabilities of a disjunction and a conjunction. -/
theorem sentenceProbability_sup_add_inf :
    sentenceProbability n p (φ ⊔ ψ) + sentenceProbability n p (φ ⊓ ψ) =
      sentenceProbability n p φ + sentenceProbability n p ψ := by
  simp only [sentenceProbability_def, Sentence.realize_sup, Sentence.realize_inf, Set.ofPred_or,
    Set.ofPred_and]
  exact measureReal_union_add_inter (Set.toFinite _).measurableSet

end TauCeti
