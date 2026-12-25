/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Basic
public import TauCeti.ModelTheory.LanguageMap
public import TauCeti.ModelTheory.ModelExistence.CountableModel
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective classes of $`L_{\omega_1\omega}` sentences

For a language map {forward_lean (ns := FirstOrder.Language)}`(g : L →ᴸ L')` and an $`L'`-sentence
$`\Theta`, an $`L`-structure $`M` lies in the projective class of $`\Theta` along $`g` when $`M`
itself, on the same carrier, expands along $`g` to a model of $`\Theta`. These are Marker's
$`\mathrm{PC}_{\omega_1\omega}` classes: the classes of $`L`-structures obtained from the models of
an $`L_{\omega_1\omega}` sentence by forgetting the symbols outside $`L`. No nonemptiness is built
in. They are the classes separated by a single $`L`-sentence in the PC separation theorem, which in
turn gives the hard direction of the López-Escobar theorem.

This file gives the basic closure properties. Every class of models of an $`L`-sentence is
projective, along the identity. Projective classes are invariant under isomorphism. A projective
class, along $`h`, of the expansions in a projective class along $`g` is projective along
$`h \circ g`. Projective classes along
{forward_lean (ns := FirstOrder.Language)}`(LHom.sumInl : L →ᴸ L.sum L₁)` are closed under binary
intersection and union: the two vocabularies $`L_1` and $`L_2` are kept apart in the sum language
({name}`FirstOrder.Language.sum`) of $`L` with the sum of $`L_1` and $`L_2`, even when $`L_1 = L_2`,
and the two sentences are translated into it along
{forward_lean (ns := FirstOrder.Language.LHom.PCMem)}`(LHom.id L).sumMap LHom.sumInl` and
{forward_lean (ns := FirstOrder.Language.LHom.PCMem)}`(LHom.id L).sumMap LHom.sumInr`. For the
union, a structure in one class must still interpret the symbols of the other vocabulary; this is
possible on a nonempty carrier, and on every carrier for relational vocabularies.

## Main definitions

* {forward}`FirstOrder.Language.LHom.PCMem`: membership in the projective class of a sentence along
  a language map.

## Main results

* {forward}`FirstOrder.Language.LHom.pcMem_id_iff`: the projective class of an $`L`-sentence along
  the identity is its class of models.
* {forward}`FirstOrder.Language.LHom.PCMem.realize_of_entails`: a nonempty member of the projective
  class of $`\Theta` along $`g` satisfies every $`L`-sentence whose image $`\Theta` entails.
* {forward}`FirstOrder.Language.StrongHomClass.pcMem_iff`: isomorphic structures lie in the same
  projective classes.
* {forward}`FirstOrder.Language.LHom.pcMem_comp_iff`: projective classes compose along composite
  language maps.
* {forward}`FirstOrder.Language.LHom.pcMem_sumInl_inf_iff`,
  {forward}`FirstOrder.Language.LHom.pcMem_sumInl_sup_iff`: projective classes along
  {name (full := FirstOrder.Language.LHom.sumInl)}`LHom.sumInl` are closed under binary intersection
  and union.

## References

* David Marker, _Lectures on Infinitary Model Theory_, Lecture Notes in Logic 46, Cambridge
  University Press, 2016, Chapter 4 ($`\mathrm{PC}_{\omega_1\omega}` classes and their separation).
* The definition of {forward (full := FirstOrder.Language.LHom.PCMem)}`PCMem` follows
  [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic) at commit
  [518a366cba97b1ae8c4dc64a297a396939bc3e0b](https://github.com/cameronfreer/infinitary-logic/tree/518a366cba97b1ae8c4dc64a297a396939bc3e0b),
  [InfinitaryLogic/ModelTheory/PCClass.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/ModelTheory/PCClass.lean),
  which has only the definition. It is placed in the
  {forward_lean (ns := FirstOrder.Language.LHom.PCMem)}`LHom` namespace here, so that
  {forward_lean (ns := FirstOrder.Language)}`fun (g : L →ᴸ L') (Θ : L'.Sentenceω) (M : Type) [L.Structure M] => g.PCMem Θ M`
  reads along the language map; the closure properties are new.
-/

public section

universe u v u' v' u'' v'' u₁ v₁ u₂ v₂ w w'

namespace FirstOrder

namespace Language

namespace LHom

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}}

/-- *Projective-class membership.* The {lean}`L`-structure {lean}`M` lies in the projective class of
the {lean}`L'`-sentence {lean}`Θ` along {lean}`g : L →ᴸ L'` when {lean}`M` itself, on the same
carrier, carries an {lean}`L'`-structure that expands it along {lean}`g` and satisfies {lean}`Θ`. No
nonemptiness is built in. -/
def PCMem (g : L →ᴸ L') (Θ : L'.Sentenceω) (M : Type w) [L.Structure M] : Prop :=
  ∃ S : L'.Structure M, @IsExpansionOn L L' g M _ S ∧ @SentenceInf.Realize L' ℕ Θ M S

variable {g : L →ᴸ L'} {Θ : L'.Sentenceω} {M : Type w} [iM : L.Structure M]

/-- Unfolding {name}`PCMem`: an expansion of {lean}`M` along {lean}`g` satisfying {lean}`Θ`. -/
theorem pcMem_iff : g.PCMem Θ M ↔
    ∃ S : L'.Structure M, @IsExpansionOn L L' g M _ S ∧ @SentenceInf.Realize L' ℕ Θ M S :=
  Iff.rfl

/-- A structure whose given expansion along {lean}`g` satisfies {lean}`Θ` lies in the projective
class of {lean}`Θ`. -/
theorem pcMem_of_isExpansionOn [L'.Structure M] [g.IsExpansionOn M]
    (h : SentenceInf.Realize Θ M) : g.PCMem Θ M :=
  ⟨_, inferInstance, h⟩

/-- A nonempty member of the projective class of {lean}`Θ` along {lean}`g` satisfies every
{lean}`L`-sentence {lean}`φ` whose image along {lean}`g` is entailed by {lean}`Θ`. The structure may
have any cardinality and lie in any universe. -/
theorem PCMem.realize_of_entails [Nonempty M] (h : g.PCMem Θ M) {φ : L.Sentenceω}
    (hφ : Θ.Entails (g.onBoundedFormulaInf φ)) : SentenceInf.Realize φ M := by
  obtain ⟨S, _, hΘ⟩ := h
  exact (realize_sentenceInf_onBoundedFormulaInf g φ).1 (hφ.realize M hΘ)

/-- *Model classes are projective.* The projective class of an {lean}`L`-sentence along the identity
is its class of models. -/
@[simp]
theorem pcMem_id_iff {Θ : L.Sentenceω} : (LHom.id L).PCMem Θ M ↔ SentenceInf.Realize Θ M := by
  refine ⟨fun ⟨S, hS, hΘ⟩ => ?_, pcMem_of_isExpansionOn⟩
  have := @realize_sentenceInf_onBoundedFormulaInf L L ℕ (LHom.id L) M iM S hS Θ
  rw [id_onBoundedFormulaInf] at this
  exact this.1 hΘ

/-- If the expansion of {lean}`M` along {lean}`h.comp g` satisfies the image of {lean}`Θ` along
{lean}`h`, then {lean}`M` lies in the projective class of {lean}`Θ` along {lean}`g`, witnessed by
the reduct along {lean}`h`. -/
theorem pcMem_of_comp {h : L' →ᴸ L''} [L''.Structure M]
    [(h.comp g).IsExpansionOn M] (hΘ : SentenceInf.Realize (h.onBoundedFormulaInf Θ) M) :
    g.PCMem Θ M := by
  let : L'.Structure M := h.reduct M
  exact ⟨_, isExpansionOn_reduct_of_comp h g M, (realize_sentenceInf_onBoundedFormulaInf h Θ).1 hΘ⟩

/-- *Composition of projective classes.* {lean}`M` lies in the projective class of
$`h(\Theta) \land \Theta'` along {lean}`h.comp g` exactly when it has an expansion $`S` along
{lean}`g` satisfying {lean}`Θ` that itself lies in the projective class of {lean}`Θ'` along
{lean}`h`. -/
theorem pcMem_comp_iff {h : L' →ᴸ L''} {Θ' : L''.Sentenceω} :
    (h.comp g).PCMem (h.onBoundedFormulaInf Θ ⊓ Θ') M ↔
      ∃ S : L'.Structure M, @IsExpansionOn L L' g M _ S ∧ @SentenceInf.Realize L' ℕ Θ M S ∧
        @PCMem L' L'' h Θ' M S := by
  constructor
  · rintro ⟨T, hT, hΘ⟩
    rw [SentenceInf.realize_inf] at hΘ
    let : L'.Structure M := h.reduct M
    exact ⟨_, isExpansionOn_reduct_of_comp h g M,
      (realize_sentenceInf_onBoundedFormulaInf h Θ).1 hΘ.1, pcMem_of_isExpansionOn hΘ.2⟩
  · rintro ⟨S, hS, hΘ, T, hT, hΘ'⟩
    refine ⟨T, inferInstance, SentenceInf.realize_inf.2
      ⟨(realize_sentenceInf_onBoundedFormulaInf h Θ).2 hΘ, hΘ'⟩⟩

section Sum

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}

/-- Expansions {lean}`S₁` and {lean}`S₂` of {lean}`M` along
{name (full := FirstOrder.Language.LHom.sumInl)}`sumInl` to {lean}`L.sum L₁` and to {lean}`L.sum L₂`
combine into one expansion $`T` to {lean}`L.sum (L₁.sum L₂)`, in which the image of an
{lean}`L.sum L₁`-sentence along {lean}`(LHom.id L).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)` holds
exactly when the sentence holds in {lean}`S₁`, and likewise for {lean}`S₂`. -/
private theorem exists_isExpansionOn_sumInl_sum (S₁ : (L.sum L₁).Structure M)
    (hS₁ : @IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁) (S₂ : (L.sum L₂).Structure M)
    (hS₂ : @IsExpansionOn L (L.sum L₂) LHom.sumInl M iM S₂) :
    ∃ T : (L.sum (L₁.sum L₂)).Structure M, @IsExpansionOn L _ LHom.sumInl M iM T ∧
      (∀ Θ₁ : (L.sum L₁).Sentenceω,
        @SentenceInf.Realize _ ℕ (((LHom.id L).sumMap LHom.sumInl).onBoundedFormulaInf Θ₁) M T ↔
          @SentenceInf.Realize _ ℕ Θ₁ M S₁) ∧
      ∀ Θ₂ : (L.sum L₂).Sentenceω,
        @SentenceInf.Realize _ ℕ (((LHom.id L).sumMap LHom.sumInr).onBoundedFormulaInf Θ₂) M T ↔
          @SentenceInf.Realize _ ℕ Θ₂ M S₂ := by
  let : L₁.Structure M := @LHom.reduct L₁ (L.sum L₁) LHom.sumInr M S₁
  let : L₂.Structure M := @LHom.reduct L₂ (L.sum L₂) LHom.sumInr M S₂
  have := @id_isExpansionOn_reduct L (L.sum L₁) LHom.sumInl M iM S₁ hS₁
  have := @id_isExpansionOn_reduct L (L.sum L₂) LHom.sumInl M iM S₂ hS₂
  have := sumMap_isExpansionOn_of_reduct (LHom.id L) (LHom.sumInl : L₁ →ᴸ L₁.sum L₂) M
  have := sumMap_isExpansionOn_of_reduct (LHom.id L) (LHom.sumInr : L₂ →ᴸ L₁.sum L₂) M
  exact ⟨_, inferInstance, fun Θ₁ => realize_sentenceInf_onBoundedFormulaInf _ Θ₁,
    fun Θ₂ => realize_sentenceInf_onBoundedFormulaInf _ Θ₂⟩

/-- A structure in the projective class, along {lean}`(LHom.sumInl : L →ᴸ L.sum L₁')`, of the image
of {lean}`Θ₁` along {lean}`(LHom.id L).sumMap ψ` lies in the projective class of {lean}`Θ₁` along
{lean}`(LHom.sumInl : L →ᴸ L.sum L₁)`.
-/
private theorem pcMem_of_pcMem_sumInl_sumMap {L₁' : Language.{u'', v''}} {ψ : L₁ →ᴸ L₁'}
    {Θ₁ : (L.sum L₁).Sentenceω}
    (h : (LHom.sumInl : L →ᴸ L.sum L₁').PCMem (((LHom.id L).sumMap ψ).onBoundedFormulaInf Θ₁) M) :
    (LHom.sumInl : L →ᴸ L.sum L₁).PCMem Θ₁ M := by
  obtain ⟨T, hT, hΘ⟩ := h
  have : (((LHom.id L).sumMap ψ).comp (LHom.sumInl : L →ᴸ L.sum L₁)).IsExpansionOn M := by
    rw [sumMap_comp_inl, comp_id]; exact hT
  exact pcMem_of_comp hΘ

/-- *Intersection of projective classes.* A structure lies in the projective classes of
{lean}`Θ₁ : Sentenceω (L.sum L₁)` and {lean}`Θ₂ : Sentenceω (L.sum L₂)` exactly when it lies in the
projective class of the conjunction of their images in {lean}`L.sum (L₁.sum L₂)`, where the new
symbols of {lean}`L₁` and {lean}`L₂` are kept apart. -/
theorem pcMem_sumInl_inf_iff {Θ₁ : (L.sum L₁).Sentenceω} {Θ₂ : (L.sum L₂).Sentenceω} :
    (LHom.sumInl : L →ᴸ L.sum (L₁.sum L₂)).PCMem
        (((LHom.id L).sumMap LHom.sumInl).onBoundedFormulaInf Θ₁ ⊓
          ((LHom.id L).sumMap LHom.sumInr).onBoundedFormulaInf Θ₂) M ↔
      (LHom.sumInl : L →ᴸ L.sum L₁).PCMem Θ₁ M ∧ (LHom.sumInl : L →ᴸ L.sum L₂).PCMem Θ₂ M := by
  constructor
  · rintro ⟨T, hT, hΘ⟩
    rw [SentenceInf.realize_inf] at hΘ
    exact ⟨pcMem_of_pcMem_sumInl_sumMap ⟨T, hT, hΘ.1⟩, pcMem_of_pcMem_sumInl_sumMap ⟨T, hT, hΘ.2⟩⟩
  · rintro ⟨⟨S₁, hS₁, hΘ₁⟩, ⟨S₂, hS₂, hΘ₂⟩⟩
    obtain ⟨T, hT, h₁, h₂⟩ := exists_isExpansionOn_sumInl_sum S₁ hS₁ S₂ hS₂
    exact ⟨T, hT, SentenceInf.realize_inf.2 ⟨(h₁ Θ₁).2 hΘ₁, (h₂ Θ₂).2 hΘ₂⟩⟩

/-- *Union of projective classes.* If {lean}`M` carries some {lean}`L₁`-structure and some
{lean}`L₂`-structure, it lies in the projective class of {lean}`Θ₁ : Sentenceω (L.sum L₁)` or of
{lean}`Θ₂ : Sentenceω (L.sum L₂)` exactly when it lies in the projective class of the disjunction of
their images in {lean}`L.sum (L₁.sum L₂)`. Both structures exist when {lean}`M` is nonempty
({name}`nonempty_structure_of_nonempty`) and, on every carrier, when {lean}`L₁` and {lean}`L₂` are
relational ({name}`nonempty_structure_of_isRelational`). -/
theorem pcMem_sumInl_sup_iff [Nonempty (L₁.Structure M)] [Nonempty (L₂.Structure M)]
    {Θ₁ : (L.sum L₁).Sentenceω} {Θ₂ : (L.sum L₂).Sentenceω} :
    (LHom.sumInl : L →ᴸ L.sum (L₁.sum L₂)).PCMem
        (((LHom.id L).sumMap LHom.sumInl).onBoundedFormulaInf Θ₁ ⊔
          ((LHom.id L).sumMap LHom.sumInr).onBoundedFormulaInf Θ₂) M ↔
      (LHom.sumInl : L →ᴸ L.sum L₁).PCMem Θ₁ M ∨ (LHom.sumInl : L →ᴸ L.sum L₂).PCMem Θ₂ M := by
  constructor
  · rintro ⟨T, hT, hΘ⟩
    rcases SentenceInf.realize_sup.1 hΘ with hΘ | hΘ
    · exact .inl (pcMem_of_pcMem_sumInl_sumMap ⟨T, hT, hΘ⟩)
    · exact .inr (pcMem_of_pcMem_sumInl_sumMap ⟨T, hT, hΘ⟩)
  · rintro (⟨S₁, hS₁, hΘ₁⟩ | ⟨S₂, hS₂, hΘ₂⟩)
    · -- interpret the symbols of `L₂` by any `L₂`-structure on `M`
      let : L₂.Structure M := Classical.arbitrary _
      obtain ⟨T, hT, h₁, -⟩ :=
        exists_isExpansionOn_sumInl_sum S₁ hS₁ (sumStructure L L₂ M) inferInstance
      exact ⟨T, hT, SentenceInf.realize_sup.2 (.inl ((h₁ Θ₁).2 hΘ₁))⟩
    · let : L₁.Structure M := Classical.arbitrary _
      obtain ⟨T, hT, -, h₂⟩ :=
        exists_isExpansionOn_sumInl_sum (sumStructure L L₁ M) inferInstance S₂ hS₂
      exact ⟨T, hT, SentenceInf.realize_sup.2 (.inr ((h₂ Θ₂).2 hΘ₂))⟩

end Sum

end LHom

namespace StrongHomClass

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {g : L →ᴸ L'} {Θ : L'.Sentenceω}
  {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- An isomorphism carries an expansion of its domain to the induced expansion of its codomain. -/
private theorem pcMem_of_equiv (e : M ≃[L] N) (h : g.PCMem Θ M) : g.PCMem Θ N := by
  obtain ⟨S, hS, hΘ⟩ := h
  let : L'.Structure N := e.toEquiv.inducedStructure
  refine ⟨_, ⟨fun {n} f x => ?_, fun {n} R x => ?_⟩, ?_⟩
  · simp only [Equiv.inducedStructure_funMap, LHom.map_onFunction]
    exact (e.map_fun f _).trans (congrArg _ (funext fun i => e.apply_symm_apply (x i)))
  · simp only [Equiv.inducedStructure_RelMap, LHom.map_onRelation]
    exact propext ((e.map_rel R _).symm.trans
      (iff_of_eq (congrArg _ (funext fun i => e.apply_symm_apply (x i)))))
  · exact (realize_sentenceInf e.toEquiv.inducedStructureEquiv Θ).1 hΘ

/-- *Isomorphism invariance of projective classes.* Isomorphic {lean}`L`-structures lie in the same
projective classes. -/
theorem pcMem_iff {F : Type*} [EquivLike F M N] [StrongHomClass L F M N] (e : F) :
    g.PCMem Θ M ↔ g.PCMem Θ N :=
  ⟨pcMem_of_equiv (StrongHomClass.toEquiv e), pcMem_of_equiv (StrongHomClass.toEquiv e).symm⟩

end StrongHomClass

end Language

end FirstOrder
