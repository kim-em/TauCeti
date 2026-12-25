/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.CodedConnectives
public import TauCeti.ModelTheory.Infinitary.Equiv
public import TauCeti.ModelTheory.Infinitary.LanguageMap
public import TauCeti.ModelTheory.Infinitary.ConstantSupport
public import Mathlib.Data.Set.Countable
import scripts.DocRoles

set_option doc.verso true

/-!
# Theories of $`L_{\omega_1\omega}` sentences

An $`L_{\omega_1\omega}` theory is a set of $`L_{\omega_1\omega}` sentences, and a structure is a
model of it when it satisfies every member. A _countable_ theory can be replaced by a single
sentence: its members, enumerated into the carrier $`\mathbb{N}` along
{name (full := TauCeti.IndexCoding.ofEncodableWith)}`IndexCoding.ofEncodableWith`, form one
countable conjunction, which a structure satisfies exactly when it is a model of the theory. Indices
that code no member carry $`\top`, so the conjunction of the empty theory holds in every structure.

Theories move along language homomorphisms, sentence by sentence; along an expansion a structure
is a model of the image of a theory exactly when it is a model of the theory.

## Main definitions

* {forward}`FirstOrder.Language.Theoryω`: the $`L_{\omega_1\omega}` theories of a language.
* {forward}`FirstOrder.Language.Theoryω.Model`: a structure satisfies every sentence of a theory.
* {forward}`FirstOrder.Language.Theoryω.conjunction`: the countable conjunction of a countable
  theory.
* {forward}`FirstOrder.Language.LHom.onTheoryω`: the image of a theory under a language
  homomorphism.
* {forward}`FirstOrder.Language.OmitsType`: a structure omits a partial type when no tuple realizes
  all of it.
* {forward}`FirstOrder.Language.OmitsFOType`: the same notion for a first-order partial type.

## Main results

* {forward}`FirstOrder.Language.Theoryω.realize_conjunction_iff`: a structure satisfies the
  conjunction of a countable theory exactly when it is a model of the theory.
* {forward}`FirstOrder.Language.Theoryω.model_constantsOn_update_iff`: reinterpreting a constant
  absent from a theory preserves modelhood.
* {forward}`FirstOrder.Language.Theoryω.Model.mono`,
  {forward}`FirstOrder.Language.Theoryω.model_empty`,
  {forward}`FirstOrder.Language.Theoryω.model_union_iff`,
  {forward}`FirstOrder.Language.Theoryω.model_insert_iff`: the basic laws of modelhood.
* {forward}`FirstOrder.Language.Theoryω.Model.bot_notMem`,
  {forward}`FirstOrder.Language.Theoryω.Model.not_notMem` and
  {forward}`FirstOrder.Language.Theoryω.Model.realize_of_imp_mem` with its companions: a theory with
  a model contains no contradiction, and the components of its compound sentences are true there.
* {forward}`FirstOrder.Language.Theoryω.model_image_toOmega_iff`: a structure is a model of the
  image of a first-order theory exactly when it is a model of the first-order theory.
* {forward}`FirstOrder.Language.StrongHomClass.theoryω_model_iff`: isomorphic structures are models
  of the same theories.
* {forward}`FirstOrder.Language.LHom.onTheoryω_model`: along an expansion, a structure is a model of
  the image of a theory exactly when it is a model of the theory.
* {forward}`Set.Countable.onTheoryω`: the image of a countable theory is countable.
* {forward}`FirstOrder.Language.not_omitsType_of_realize`: a structure satisfying the existential
  closure of $`\varphi` and every the universal closure of $`\varphi \to \psi` with $`\psi \in p`
  does not omit $`p`.
* {forward}`FirstOrder.Language.omitsType_image_toOmega_iff`: a structure omits a first-order
  partial type exactly when it omits its image in $`L_{\omega_1\omega}`.

## References

* The definitions follow
  [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic) at commit
  [518a366cba97b1ae8c4dc64a297a396939bc3e0b][infinitary-logic-518a366],
  [InfinitaryLogic/Lomega1omega/Theory.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Lomega1omega/Theory.lean),
  and the shape of Mathlib's first-order
  {forward_lean (ns := FirstOrder.Language.Theoryω.Model)}`Theory` and
  {name (full := FirstOrder.Language.Theory.Model)}`Theory.Model`.
* Divergences from that source: only theories, modelhood and the countable conjunction are taken
  from it; the conjunction is the coded conjunction
  {name (full := FirstOrder.Language.BoundedFormulaInf.iInfAlong)}`iInfAlong` along
  {name (full := TauCeti.IndexCoding.ofEncodableWith)}`IndexCoding.ofEncodableWith`, so the empty
  theory needs no separate case.
* {forward}`FirstOrder.Language.LHom.onTheoryω`, {forward}`FirstOrder.Language.LHom.mem_onTheoryω`
  and {forward}`FirstOrder.Language.LHom.onTheoryω_model` follow Mathlib's first-order
  {name (full := FirstOrder.Language.LHom.onTheory)}`LHom.onTheory`,
  {name (full := FirstOrder.Language.LHom.mem_onTheory)}`LHom.mem_onTheory` and
  {name (full := FirstOrder.Language.LHom.onTheory_model)}`LHom.onTheory_model`.

[infinitary-logic-518a366]: https://github.com/cameronfreer/infinitary-logic/tree/518a366cba97b1ae8c4dc64a297a396939bc3e0b
-/

public section

universe u v u' v' w w' uγ

namespace FirstOrder

namespace Language

variable (L : Language.{u, v})

/-- An $`L_{\omega_1\omega}` theory: a set of $`L_{\omega_1\omega}` sentences. -/
abbrev Theoryω := Set L.Sentenceω

variable {L}

namespace Theoryω

variable {T T' : L.Theoryω} {M : Type w} [L.Structure M]

/-- A structure is a *model* of an $`L_{\omega_1\omega}` theory when it satisfies every sentence of
the theory. -/
def Model (T : L.Theoryω) (M : Type w) [L.Structure M] : Prop :=
  ∀ φ ∈ T, SentenceInf.Realize φ M

/-- Unfolding lemma for {name}`Theoryω.Model`. -/
theorem model_iff : T.Model M ↔ ∀ φ ∈ T, SentenceInf.Realize φ M :=
  Iff.rfl

/-- A model of a theory satisfies each of its sentences. -/
theorem Model.realize_of_mem (h : T.Model M) {φ : L.Sentenceω} (hφ : φ ∈ T) :
    SentenceInf.Realize φ M :=
  h φ hφ

/-- A model of a theory is a model of every subtheory. -/
theorem Model.mono (h : T'.Model M) (hT : T ⊆ T') : T.Model M :=
  fun φ hφ => h φ (hT hφ)

/-- Every structure is a model of the empty theory. -/
@[simp]
theorem model_empty : (∅ : L.Theoryω).Model M :=
  fun _ h => h.elim

/-- A structure is a model of a union exactly when it is a model of both theories. -/
@[simp]
theorem model_union_iff : (T ∪ T').Model M ↔ T.Model M ∧ T'.Model M := by
  simp only [model_iff, Set.mem_union, or_imp, forall_and]

/-- A structure is a model of {lean}`insert φ T` exactly when it satisfies {lean}`φ` and is a model
of {lean}`T`. -/
@[simp]
theorem model_insert_iff {φ : L.Sentenceω} :
    (insert φ T).Model M ↔ SentenceInf.Realize φ M ∧ T.Model M := by
  simp only [model_iff, Set.mem_insert_iff, forall_eq_or_imp]

/-- A structure is a model of {lean}`({φ} : L.Theoryω)` exactly when it satisfies {lean}`φ`. -/
@[simp]
theorem model_singleton_iff {φ : L.Sentenceω} :
    ({φ} : L.Theoryω).Model M ↔ SentenceInf.Realize φ M := by
  simp only [model_iff, Set.mem_singleton_iff, forall_eq]

/-- A structure is a model of the image of a first-order theory in $`L_{\omega_1\omega}` exactly
when it is a model of the first-order theory. -/
@[simp]
theorem model_image_toOmega_iff {T : L.Theory} :
    Model (BoundedFormula.toOmega '' T) M ↔ M ⊨ T := by
  simp only [model_iff, Set.forall_mem_image, Sentence.realize_toInf, Theory.model_iff]

/-! ### Sentences of a theory with a model

In a model of $`T`, the components of a compound sentence of $`T` that a consistency property adds
are true. -/

/-- A theory with a model does not contain {lean}`(⊥ : L.Sentenceω)`. -/
theorem Model.bot_notMem (h : T.Model M) : (⊥ : L.Sentenceω) ∉ T := fun hb =>
  SentenceInf.realize_bot.1 (h.realize_of_mem hb)

/-- A theory with a model does not contain a sentence together with its negation. -/
theorem Model.not_notMem (h : T.Model M) {φ : L.Sentenceω} (hφ : φ ∈ T) : φ.not ∉ T := fun hn =>
  SentenceInf.realize_not.1 (h.realize_of_mem hn) (h.realize_of_mem hφ)

/-- In a model of {lean}`T`, an implication in {lean}`T` has a false hypothesis or a true
conclusion. -/
theorem Model.realize_of_imp_mem (h : T.Model M) {φ ψ : L.Sentenceω} (hφψ : φ.imp ψ ∈ T) :
    SentenceInf.Realize φ.not M ∨ SentenceInf.Realize ψ M := by
  rw [SentenceInf.realize_not]
  exact imp_iff_not_or.1 (SentenceInf.realize_imp.1 (h.realize_of_mem hφψ))

/-- In a model of {lean}`T`, a negated implication in {lean}`T` has a true hypothesis and a false
conclusion. -/
theorem Model.realize_of_not_imp_mem (h : T.Model M) {φ ψ : L.Sentenceω}
    (hφψ : (φ.imp ψ).not ∈ T) : SentenceInf.Realize φ M ∧ SentenceInf.Realize ψ.not M := by
  simpa only [SentenceInf.realize_not, SentenceInf.realize_imp, Classical.not_imp] using
    h.realize_of_mem hφψ

/-- In a model of {lean}`T`, a negated conjunction in {lean}`T` has a false conjunct. -/
theorem Model.realize_of_not_iInf_mem (h : T.Model M) {φs : ℕ → L.Sentenceω}
    (hφs : (BoundedFormulaInf.iInf φs).not ∈ T) : ∃ k, SentenceInf.Realize (φs k).not M := by
  simpa only [SentenceInf.realize_not, SentenceInf.realize_iInf, not_forall] using
    h.realize_of_mem hφs

/-- In a model of {lean}`T`, every disjunct of a negated disjunction in {lean}`T` is false. -/
theorem Model.realize_of_not_iSup_mem (h : T.Model M) {φs : ℕ → L.Sentenceω}
    (hφs : (BoundedFormulaInf.iSup φs).not ∈ T) (k : ℕ) : SentenceInf.Realize (φs k).not M :=
  SentenceInf.realize_not.2 fun hk =>
    SentenceInf.realize_not.1 (h.realize_of_mem hφs) (SentenceInf.realize_iSup.2 ⟨k, hk⟩)

/-! ### The conjunction of a countable theory -/

/-- The *conjunction of a countable theory*: its sentences, enumerated into the carrier
$`\mathbb{N}` along
{name (full := TauCeti.IndexCoding.ofEncodableWith)}`IndexCoding.ofEncodableWith`, joined by one
countable conjunction. Indices that code no sentence carry {lean}`(⊤ : L.Sentenceω)`. -/
noncomputable def conjunction (T : L.Theoryω) (hT : T.Countable) : L.Sentenceω :=
  BoundedFormulaInf.iInfAlong (TauCeti.IndexCoding.ofEncodableWith hT.toEncodable)
    fun φ : T => φ.val

/-- The conjunction of a countable theory is the coded conjunction of its sentences. -/
theorem conjunction_def (T : L.Theoryω) (hT : T.Countable) :
    T.conjunction hT = BoundedFormulaInf.iInfAlong
      (TauCeti.IndexCoding.ofEncodableWith hT.toEncodable) fun φ : T => φ.val :=
  (rfl)

/-- *A countable theory is one sentence.* A structure satisfies the conjunction of a countable
theory exactly when it is a model of the theory. -/
@[simp]
theorem realize_conjunction_iff (hT : T.Countable) :
    SentenceInf.Realize (T.conjunction hT) M ↔ T.Model M := by
  rw [SentenceInf.realize_def, FormulaInf.realize_def, conjunction_def,
    BoundedFormulaInf.realize_iInfAlong, model_iff]
  simp only [Subtype.forall, SentenceInf.realize_def, FormulaInf.realize_def]

/-- Reinterpreting a constant absent from every sentence of a theory preserves modelhood. -/
theorem model_constantsOn_update_iff {γ : Type uγ} [DecidableEq γ]
    {M : Type w} [L.Structure M] (e : γ → M) {c : γ} (m : M)
    {T : L[[γ]].Theoryω} (hc : ∀ φ ∈ T, c ∉ φ.constantSupport) :
    @Model _ T M (@withConstantsStructure L M _ γ
      (constantsOn.structure (Function.update e c m))) ↔
      @Model _ T M (@withConstantsStructure L M _ γ (constantsOn.structure e)) := by
  simp only [model_iff, SentenceInf.realize_def, FormulaInf.realize_def]
  apply forall₂_congr
  intro φ hφ
  exact φ.realize_congr_of_eqOn_constantSupport
    (fun d hd => Function.update_of_ne (by rintro rfl; exact hc φ hφ hd : d ≠ c) m e)
    Empty.elim default

end Theoryω

/-! ### Omitting types -/

/-- A structure *omits* a set {lean}`p` of $`L_{\omega_1\omega}` formulas in {lean}`n` bound
variables, a partial type, when no {lean}`n`-tuple of the structure realizes every member of
{lean}`p`. -/
def OmitsType (M : Type w) [L.Structure M] {n : ℕ} (p : Set (L.BoundedFormulaω Empty n)) : Prop :=
  ∀ a : Fin n → M, ∃ φ ∈ p, ¬ φ.Realize Empty.elim a

/-- Unfolding lemma for {name}`OmitsType`. -/
theorem omitsType_iff {M : Type w} [L.Structure M] {n : ℕ} {p : Set (L.BoundedFormulaω Empty n)} :
    OmitsType M p ↔ ∀ a : Fin n → M, ∃ φ ∈ p, ¬ φ.Realize Empty.elim a :=
  Iff.rfl

/-- A structure satisfying {lean}`φ.exs` and every sentence the universal closure of
$`\varphi \to \psi` with $`\psi \in p` does not omit {lean}`p`: a tuple satisfying {lean}`φ`
satisfies all of {lean}`p`. -/
theorem not_omitsType_of_realize {M : Type w} [L.Structure M] {n : ℕ}
    {p : Set (L.BoundedFormulaω Empty n)} {φ : L.BoundedFormulaω Empty n}
    (hφ : SentenceInf.Realize φ.exs M) (hp : ∀ ψ ∈ p, SentenceInf.Realize (φ.imp ψ).alls M) :
    ¬OmitsType M p := by
  simp only [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_exs,
    BoundedFormulaInf.realize_alls, BoundedFormulaInf.realize_imp] at hφ hp
  obtain ⟨a, ha⟩ := hφ
  intro hM
  obtain ⟨ψ, hψ, hψa⟩ := omitsType_iff.1 hM a
  exact hψa (hp ψ hψ a ha)

/-- A structure *omits* a set {lean}`p` of first-order formulas in {lean}`n` bound variables, a
first-order partial type, when no {lean}`n`-tuple of the structure realizes every member of
{lean}`p`. -/
def OmitsFOType (M : Type w) [L.Structure M] {n : ℕ} (p : Set (L.BoundedFormula Empty n)) :
    Prop :=
  ∀ a : Fin n → M, ∃ φ ∈ p, ¬ φ.Realize Empty.elim a

section OmitsFOType

variable {M : Type w} [L.Structure M] {n : ℕ} {p q : Set (L.BoundedFormula Empty n)}

/-- Unfolding lemma for {name}`OmitsFOType`. -/
theorem omitsFOType_iff :
    OmitsFOType M p ↔ ∀ a : Fin n → M, ∃ φ ∈ p, ¬ φ.Realize Empty.elim a :=
  Iff.rfl

/-- A structure omitting a partial type omits every larger one. -/
theorem OmitsFOType.mono (h : OmitsFOType M p) (hpq : p ⊆ q) : OmitsFOType M q := fun a =>
  let ⟨φ, hφ, hφa⟩ := h a
  ⟨φ, hpq hφ, hφa⟩

/-- A structure omits a first-order partial type exactly when it omits the image of the type in
$`L_{\omega_1\omega}`. -/
@[simp]
theorem omitsType_image_toOmega_iff :
    OmitsType M (BoundedFormula.toOmega '' p) ↔ OmitsFOType M p := by
  simp only [omitsType_iff, omitsFOType_iff, Set.exists_mem_image, BoundedFormula.toOmega,
    BoundedFormula.realize_toInf]

/-- A structure omits the empty partial type exactly when it has no {lean}`n`-tuple. So no nonempty
structure omits it, and at $`n = 0` no structure does. -/
@[simp]
theorem omitsFOType_empty_iff :
    OmitsFOType M (∅ : Set (L.BoundedFormula Empty n)) ↔ IsEmpty (Fin n → M) := by
  simp only [omitsFOType_iff, Set.mem_empty_iff_false, false_and, exists_false, isEmpty_iff]

/-- A structure omits a single formula exactly when no tuple satisfies it. -/
@[simp]
theorem omitsFOType_singleton_iff {ψ : L.BoundedFormula Empty n} :
    OmitsFOType M {ψ} ↔ ∀ a : Fin n → M, ¬ψ.Realize Empty.elim a := by
  simp only [omitsFOType_iff, Set.mem_singleton_iff, exists_eq_left]

/-- A structure omits a single sentence exactly when it does not satisfy it. -/
theorem omitsFOType_singleton_sentence_iff {ψ : L.Sentence} : OmitsFOType M {ψ} ↔ ¬M ⊨ ψ := by
  rw [omitsFOType_singleton_iff, Unique.forall_iff, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim]

/-- Every structure omits the partial type {lean}`({⊥} : Set (L.BoundedFormula Empty n))`. -/
theorem omitsFOType_singleton_bot : OmitsFOType M ({⊥} : Set (L.BoundedFormula Empty n)) :=
  omitsFOType_singleton_iff.2 fun _ => BoundedFormula.realize_bot.1

end OmitsFOType

namespace LHom

variable {L' : Language.{u', v'}}

/-- The image of an $`L_{\omega_1\omega}` theory under a language homomorphism: the images of its
sentences. -/
def onTheoryω (g : L →ᴸ L') (T : L.Theoryω) : L'.Theoryω :=
  g.onBoundedFormulaInf '' T

/-- The image of a theory is the image of its sentences. -/
theorem onTheoryω_def (g : L →ᴸ L') (T : L.Theoryω) : g.onTheoryω T = g.onBoundedFormulaInf '' T :=
  (rfl)

/-- Membership in the image of a theory. -/
@[simp]
theorem mem_onTheoryω {g : L →ᴸ L'} {T : L.Theoryω} {φ : L'.Sentenceω} :
    φ ∈ g.onTheoryω T ↔ ∃ φ₀ ∈ T, g.onBoundedFormulaInf φ₀ = φ :=
  Iff.rfl

/-- *Modelhood along an expansion.* If the {lean}`L'`-structure on {lean}`M` expands its
{lean}`L`-structure along {lean}`g`, then {lean}`M` is a model of the image of {lean}`T` exactly
when it is a model of {lean}`T`. No injectivity of {lean}`g` and no countability of {lean}`T` is
needed. This is the infinitary form of Mathlib's {name}`LHom.onTheory_model`. -/
@[simp]
theorem onTheoryω_model (g : L →ᴸ L') {M : Type w} [L.Structure M] [L'.Structure M]
    [g.IsExpansionOn M] (T : L.Theoryω) : (g.onTheoryω T).Model M ↔ T.Model M := by
  simp only [Theoryω.model_iff, mem_onTheoryω, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, SentenceInf.realize_def, FormulaInf.realize_def,
    realize_onBoundedFormulaInf]

end LHom

/-- The image of a countable theory under a language homomorphism is countable. -/
theorem _root_.Set.Countable.onTheoryω {L' : Language.{u', v'}} {T : L.Theoryω} (hT : T.Countable)
    (g : L →ᴸ L') : (g.onTheoryω T).Countable :=
  hT.image _

namespace StrongHomClass

variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
  {F : Type*} [EquivLike F M N] [StrongHomClass L F M N]

/-- Isomorphic structures are models of the same $`L_{\omega_1\omega}` theories. -/
theorem theoryω_model_iff (g : F) (T : L.Theoryω) : T.Model M ↔ T.Model N := by
  simp only [Theoryω.model_iff, StrongHomClass.realize_sentenceInf g]

end StrongHomClass

end Language

end FirstOrder
