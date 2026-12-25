/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.GraphTranslation.BackTranslate
public import TauCeti.ModelTheory.Infinitary.GraphTranslation.Reconstruct
public import TauCeti.ModelTheory.Infinitary.Satisfiability
import scripts.DocRoles

set_option doc.verso true

/-!
# Transfer of entailment through the graph translation

The graph translation
{name (full := FirstOrder.Language.BoundedFormulaInf.relationalize)}`BoundedFormulaInf.relationalize`
sends $`L_{\omega_1\omega}` sentences of a language $`L` to sentences of the relational graph
language
{name (scope := "TauCeti.ModelTheory.Infinitary.GraphTranslation.Language")}`FirstOrder.Language.graphLanguage`
of $`L`. Together with the graph axioms {name}`FirstOrder.Language.graphAxioms`, whose countable
conjunction says that the graph relations of the given function symbols are graphs of functions, it
transfers entailment: $`\varphi \models \psi` holds exactly when the graph axioms of the function
symbols of $`\varphi` together with the translation of $`\varphi` entail that the graph axioms of
the function symbols of $`\psi` imply the translation of $`\psi`
({forward (full := FirstOrder.Language.Sentenceω.entails_iff_graphTranslation)}`Sentenceω.entails_iff_graphTranslation`).
The forward direction reads an $`L`-structure off a model of the graph axioms
({forward_lean (ns := FirstOrder.Language.Sentenceω)}`reconstructStructure`); the backward direction
uses the graph expansion of an $`L`-structure.

The graph language is relational, so this is how entailments between sentences of an arbitrary
language reach theorems proved for relational languages, such as interpolation theorems. Conversely,
entailments to or from a graph-language sentence return to $`L` along
{name (full := FirstOrder.Language.BoundedFormulaInf.backTranslate)}`BoundedFormulaInf.backTranslate`
({forward (full := FirstOrder.Language.Sentenceω.entails_backTranslate_of_graphAxioms_inf_relationalize)}`Sentenceω.entails_backTranslate_of_graphAxioms_inf_relationalize`,
{forward (full := FirstOrder.Language.Sentenceω.backTranslate_entails_of_graphAxioms_imp_relationalize)}`Sentenceω.backTranslate_entails_of_graphAxioms_imp_relationalize`).

## Main results

* {forward}`FirstOrder.Language.Sentenceω.entails_iff_graphTranslation`: entailment between
  sentences of $`L` is entailment between their translations, relative to the graph axioms.
* {forward}`FirstOrder.Language.Sentenceω.entails_backTranslate_of_graphAxioms_inf_relationalize`
  and
  {forward}`FirstOrder.Language.Sentenceω.backTranslate_entails_of_graphAxioms_imp_relationalize`:
  entailments in the graph language between a translation and another sentence return to $`L` along
  back-translation.

## References

* The transfer of entailment follows the source's graph-translation entailment lemma of
  [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic) at commit
  [518a366cba97b1ae8c4dc64a297a396939bc3e0b](https://github.com/cameronfreer/infinitary-logic/tree/518a366cba97b1ae8c4dc64a297a396939bc3e0b),
  in
  [InfinitaryLogic/Methods/Interpolation/CraigArbitrary.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Methods/Interpolation/CraigArbitrary.lean).
  Divergences from that source: languages and structures live in arbitrary universes, the graph
  axioms are the countable conjunction of the theory
  {forward_lean (ns := FirstOrder.Language.Sentenceω)}`graphAxioms`, and the transfer is stated as
  an equivalence.
-/

public section

universe u v

namespace FirstOrder

namespace Language

open BoundedFormulaInf

variable {L : Language.{u, v}}

/-- *Entailment through the graph translation*: a sentence {lean}`φ` of {lean}`L` entails {lean}`ψ`
exactly when, in the graph language, the graph axioms of the function symbols of {lean}`φ` together
with the translation of {lean}`φ` entail that the graph axioms of the function symbols of {lean}`ψ`
imply the translation of {lean}`ψ`. -/
theorem Sentenceω.entails_iff_graphTranslation {φ ψ : L.Sentenceω}
    {hφ : (graphAxioms φ.functionsIn).Countable} {hψ : (graphAxioms ψ.functionsIn).Countable} :
    φ.Entails ψ ↔
      Sentenceω.Entails ((graphAxioms φ.functionsIn).conjunction hφ ⊓ φ.relationalize)
        (((graphAxioms ψ.functionsIn).conjunction hψ).imp ψ.relationalize) := by
  simp only [Sentenceω.entails_iff, SentenceInf.realize_inf, SentenceInf.realize_imp,
    Theoryω.realize_conjunction_iff]
  constructor
  · rintro h N _ _ ⟨hAφ, hφN⟩ hAψ
    have hA : (graphAxioms (φ.functionsIn ∪ ψ.functionsIn)).Model N := by
      rw [graphAxioms_union]
      exact Theoryω.model_union_iff.2 ⟨hAφ, hAψ⟩
    let := reconstructStructure L N
    rw [Sentenceω.realize_relationalize_reconstructStructure φ hA Set.subset_union_left] at hφN
    exact (Sentenceω.realize_relationalize_reconstructStructure ψ hA Set.subset_union_right).2
      (h N hφN)
  · intro h M _ _ hφM
    let := graphExpansion L M
    exact (Sentenceω.realize_relationalize ψ).1 (h M ⟨model_graphAxioms_graphExpansion L M _,
      (Sentenceω.realize_relationalize φ).2 hφM⟩ (model_graphAxioms_graphExpansion L M _))

/-- *Left entailment transfer along back-translation*: if the countable conjunction of
{lean}`graphAxioms F` together with {lean}`φ.relationalize` entails {lean}`θ` in
{lean}`L.graphLanguage`, then {lean}`φ` entails {lean}`θ.backTranslate` in {lean}`L`. -/
theorem Sentenceω.entails_backTranslate_of_graphAxioms_inf_relationalize
    {F : Set (Σ n, L.Functions n)} {hF : (graphAxioms F).Countable}
    {φ : L.Sentenceω} {θ : L.graphLanguage.Sentenceω}
    (h : Sentenceω.Entails ((graphAxioms F).conjunction hF ⊓ φ.relationalize) θ) :
    Sentenceω.Entails φ θ.backTranslate := by
  refine Sentenceω.entails_iff.2 fun M _ _ hφM => ?_
  let := graphExpansion L M
  have hA : SentenceInf.Realize ((graphAxioms F).conjunction hF) M :=
    (Theoryω.realize_conjunction_iff hF).2 (model_graphAxioms_graphExpansion L M F)
  exact (SentenceInf.realize_backTranslate θ).2 (Sentenceω.entails_iff.1 h M
    (SentenceInf.realize_inf.2 ⟨hA, (Sentenceω.realize_relationalize φ).2 hφM⟩))

/-- *Right entailment transfer along back-translation*: if {lean}`θ` entails in
{lean}`L.graphLanguage` that the countable conjunction of {lean}`graphAxioms F` implies
{lean}`ψ.relationalize`, then {lean}`θ.backTranslate` entails {lean}`ψ` in {lean}`L`. -/
theorem Sentenceω.backTranslate_entails_of_graphAxioms_imp_relationalize
    {F : Set (Σ n, L.Functions n)} {hF : (graphAxioms F).Countable}
    {ψ : L.Sentenceω} {θ : L.graphLanguage.Sentenceω}
    (h : Sentenceω.Entails θ (((graphAxioms F).conjunction hF).imp ψ.relationalize)) :
    Sentenceω.Entails θ.backTranslate ψ := by
  refine Sentenceω.entails_iff.2 fun M _ _ hθM => ?_
  let := graphExpansion L M
  have hA : SentenceInf.Realize ((graphAxioms F).conjunction hF) M :=
    (Theoryω.realize_conjunction_iff hF).2 (model_graphAxioms_graphExpansion L M F)
  exact (Sentenceω.realize_relationalize ψ).1 (SentenceInf.realize_imp.1
    (Sentenceω.entails_iff.1 h M ((SentenceInf.realize_backTranslate θ).1 hθM)) hA)

end Language

end FirstOrder
