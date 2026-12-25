/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Counting.Scattered.Vaught
public import TauCeti.ModelTheory.RelationalConfiguration.FragmentSpectrum
import TauCeti.ModelTheory.RelationalConfiguration.Sentence.Spectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# Fragment-spectrum characterizations of scattered classes and sentences

Classically, an $`L_{\omega_1\omega}` sentence $`\varphi` is called _scattered_ (Morley 1970;
Marker, the chapter on Vaught counterexamples) when every countable fragment realizes only countably
many $`n`-types across the countable models of $`\varphi`. In this library,
{name}`TauCeti.BFScattered` of $`K` defines scatteredness of a class
{forward_lean (ns := TauCeti)}`(K : Set (RelationalConfiguration L ℕ))` combinatorially through
countable back-and-forth levels, while {forward_lean (ns := TauCeti)}`IsThinOnNatModels φ`
records the descriptive condition that $`\operatorname{modelsOf}_{\mathbb{N}}(\varphi)` contains
no nonempty perfect set of pairwise non-isomorphic configurations.

This file connects those notions to the fragment type spectra of
{module}`TauCeti.ModelTheory.RelationalConfiguration.FragmentSpectrum`:

* On $`\mathbb{N}`, any back-and-forth scattered set $`K` has countable $`n`-type spectrum for every
  fragment with countable $`n`-slice ({forward}`TauCeti.BFScattered.countable_typeSpectrum`), with
  no Borelness hypothesis on $`K` and no countability hypothesis on $`L`.
* Conversely, in a relational language with countably many relation symbols of each arity, any set
  {forward_lean (ns := TauCeti)}`(K : Set (RelationalConfiguration L ℕ))` on which every countable
  fragment has countable type spectra at all arities is back-and-forth scattered
  ({forward}`TauCeti.bfScattered_of_countable_typeSpectrum`, hence
  {forward}`TauCeti.bfScattered_iff_countable_typeSpectrum`) and therefore meets at most
  {forward_lean}`ℵ₁` isomorphism classes
  ({forward}`TauCeti.mk_isoClasses_le_aleph_one_of_countable_typeSpectrum`), still without Borelness
  or isomorphism invariance of $`K`.
* Specializing to $`\operatorname{modelsOf}(\varphi)`, thinness of an infinitary sentence with
  countable branching on $`\mathbb{N}` is equivalent to countability of all countable-fragment type
  spectra on $`\operatorname{modelsOf}_{\mathbb{N}}(\varphi)`
  ({forward}`TauCeti.isThinOnNatModels_iff_countable_typeSpectrum`); for an $`L_{\omega_1\omega}`
  sentence $`\varphi` it suffices to ask this of the countable fragments containing $`\varphi`,
  which is Morley's definition of a scattered sentence
  ({forward}`TauCeti.isThinOnNatModels_iff_forall_mem_countable_typeSpectrum`). Absence of a perfect
  set of countable models across all countable carriers is equivalent to countable fragment spectra
  on $`\mathbb{N}` and on every finite carrier {forward_lean}`Fin d`
  ({forward}`TauCeti.not_hasPerfectlyManyCountableModels_iff_countable_typeSpectrum`).
* Consequently, Vaught's conjecture—and under $`\aleph_1 < \mathfrak{c}` the cardinal Vaught
  conjecture—is equivalent to countability of
  $`\operatorname{Quotient}(\operatorname{isoSetoidOn}(\mathbb{N}, \varphi))` for every
  $`L_{\omega_1\omega}` sentence whose countable fragments all have countable type spectra on
  $`\mathbb{N}` ({forward}`TauCeti.vaughtConjecture_iff_countable_typeSpectrum` and
  {forward}`TauCeti.cardinalVaughtConjecture_iff_countable_typeSpectrum`).

## Main results

* {forward}`TauCeti.BFScattered.countable_typeSpectrum` and
  {forward}`TauCeti.bfScattered_iff_countable_typeSpectrum`: in a countable relational vocabulary,
  back-and-forth scatteredness of an arbitrary set $`K` on $`\mathbb{N}` is equivalent to
  countability of $`\operatorname{typeSpectrum}_F(n, K)` for every countable fragment $`F` and arity
  $`n : \mathbb{N}`.
* {forward}`TauCeti.mk_isoClasses_le_aleph_one_of_countable_typeSpectrum`: countable fragment
  spectra on $`K` bound the isomorphism classes met by $`K` on $`\mathbb{N}` by {forward_lean}`ℵ₁`.
* {forward}`TauCeti.isThinOn_of_countable_typeSpectrum_zero`: on any countable carrier, countable
  arity-$`0` spectra of all countable fragments already force thinness, since the arity-$`0`
  spectrum of {forward_lean (ns := FirstOrder.Language)}`Fragment.ofTheory (Set.range θ)`
  determines the truth sequences of $`\theta`.
* {forward}`TauCeti.isThinOnNatModels_iff_countable_typeSpectrum` and
  {forward}`TauCeti.isThinOnNatModels_iff_forall_mem_countable_typeSpectrum`: in a countable
  relational vocabulary, thinness on $`\mathbb{N}` of a sentence with countable branching equals
  classical scatteredness via countable fragment spectra, for all countable fragments or only those
  containing $`\varphi`.
* {forward}`TauCeti.not_hasPerfectlyManyCountableModels_iff_countable_typeSpectrum` and
  {forward}`TauCeti.countableModelCount_le_aleph_one_of_countable_typeSpectrum`: extension across
  $`\mathbb{N}` and all finite carriers {forward_lean}`Fin d`.
* {forward}`TauCeti.vaughtConjecture_iff_countable_typeSpectrum` and
  {forward}`TauCeti.cardinalVaughtConjecture_iff_countable_typeSpectrum`: the classical
  fragment-spectrum formulations of Vaught's conjecture.

## References

* D. Marker, _Lectures on Infinitary Model Theory_, Cambridge University Press, 2016, Chapter 1
  (countable fragments and fragment $`n`-types) and the chapters on the space of countable models
  and Vaught counterexamples (scattered sentences).
* M. Morley, _The number of countable models_, J. Symbolic Logic 35 (1970), 14–18.
* J. Baldwin, S. Friedman, M. Koerwien and M. C. Laskowski, *Three red herrings around Vaught's
  conjecture*, Trans. Amer. Math. Soc. 368 (2016), 3673–3694, Theorem 3.3 and Lemma 3.4.
* J. H. Silver, *Counting the number of equivalence classes of Borel and coanalytic equivalence
  relations*, Annals of Mathematical Logic 18 (1980), 1–28.
* Related formalizations appear in Cameron Freer's
  [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic) at commit
  [518a366cba97b1ae8c4dc64a297a396939bc3e0b](https://github.com/cameronfreer/infinitary-logic/commit/518a366cba97b1ae8c4dc64a297a396939bc3e0b),
  [InfinitaryLogic/Descriptive/RealizedSpectrum.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Descriptive/RealizedSpectrum.lean)
  and
  [InfinitaryLogic/Conditional/FragmentSpectrumThin.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Conditional/FragmentSpectrumThin.lean)
  (Apache-2.0); here the equivalence with {name}`TauCeti.BFScattered` is unconditional on $`K` and
  Silver's theorem is discharged unconditionally.
-/

public section

universe u v w uι

open FirstOrder FirstOrder.Language Cardinal Ordinal Set

namespace TauCeti

open RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational] {ι : Type uι} {n : ℕ}
  {K : Set (RelationalConfiguration L ℕ)}

/-! ### Arbitrary configuration classes on $`\mathbb{N}` -/

/-- *Back-and-forth scattered sets have countable fragment spectra.* If {lean}`K` is back-and-forth
scattered on $`\mathbb{N}`, then {lean}`F.typeSpectrum n K` is countable whenever {lean}`F.slice n`
is countable. Neither Borelness of {lean}`K` nor countability of {lean}`L` is assumed. -/
theorem BFScattered.countable_typeSpectrum (hK : BFScattered K) {F : Fragment L}
    (hF : (F.slice n).Countable) :
    (F.typeSpectrum n K).Countable :=
  countable_typeSpectrum_of_countable_bfEquivSetoid hF (bfScattered_iff.mp hK)

/-- *Countable fragment spectra imply back-and-forth scatteredness.* In a relational language with
countably many relation symbols of each arity, any set {lean}`K` of configurations on $`\mathbb{N}`
on which every countable fragment has a countable type spectrum at every arity is back-and-forth
scattered. No Borelness or isomorphism invariance of {lean}`K` is required. -/
theorem bfScattered_of_countable_typeSpectrum [∀ k, Countable (L.Relations k)]
    (hspec : ∀ F : Fragment L,
      (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
        ∀ m : ℕ, (F.typeSpectrum m K).Countable) :
    BFScattered K :=
  bfScattered_iff.2 fun _ hα =>
    countable_quotient_comap_bfEquivSetoid_of_countable_typeSpectrum hspec hα

/-- *Fragment-spectrum characterization of back-and-forth scattered sets.* In a relational language
with countably many relation symbols of each arity, an arbitrary set {lean}`K` of configurations on
$`\mathbb{N}` is back-and-forth scattered if and only if every countable fragment $`F` has a
countable type spectrum on {lean}`K` at every arity $`n`. -/
theorem bfScattered_iff_countable_typeSpectrum [∀ k, Countable (L.Relations k)] :
    BFScattered K ↔
      ∀ F : Fragment L,
        (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
          ∀ n : ℕ, (F.typeSpectrum n K).Countable :=
  ⟨fun hK F hF n => hK.countable_typeSpectrum (F.slice_countable hF n),
    bfScattered_of_countable_typeSpectrum⟩

/-- *At most {lean}`ℵ₁` isomorphism classes from countable fragment spectra.* In a relational
language with countably many relation symbols of each arity, any set {lean}`K` of configurations on
$`\mathbb{N}` on which every countable fragment has countable type spectra at all arities meets at
most {lean}`ℵ₁` isomorphism classes. Because $`\operatorname{isoSetoidOn}(\mathbb{N}, \varphi)` is
an abbreviation, this applies directly to $`\operatorname{modelsOf}(\varphi)`. -/
theorem mk_isoClasses_le_aleph_one_of_countable_typeSpectrum [∀ k, Countable (L.Relations k)]
    (hspec : ∀ F : Fragment L,
      (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
        ∀ m : ℕ, (F.typeSpectrum m K).Countable) :
    #(Quotient ((isoSetoid L ℕ).comap (Subtype.val : K → _))) ≤ ℵ₁ :=
  mk_isoClasses_le_aleph_one_of_countable_levels K
    (bfScattered_iff.1 (bfScattered_of_countable_typeSpectrum hspec))

/-- *Countable arity-zero spectra imply thinness.* On a countable carrier in a relational language
with countably many relation symbols of each arity, if every countable fragment has a countable
arity-$`0` type spectrum on {lean}`C`, then {lean}`C` is thin for isomorphism: the arity-$`0`
spectrum of {forward_lean}`Fragment.ofTheory (Set.range θ)` determines the truth sequences of
$`\theta`. Neither measurability nor isomorphism invariance of {lean}`C` is required. -/
theorem isThinOn_of_countable_typeSpectrum_zero [∀ k, Countable (L.Relations k)] {V : Type w}
    [Countable V] {C : Set (RelationalConfiguration L V)}
    (h : ∀ F : Fragment L, (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
      (F.typeSpectrum 0 C).Countable) :
    (isoSetoid L V).IsThinOn C := by
  classical
  refine isThinOn_of_forall_countable_image_sentenceTheory fun θ => ?_
  refine ((countable_image_mem_modelsOf_of_countable_typeSpectrum θ
    (h _ (Fragment.ofTheory_countable (countable_range θ)))).image
      fun s i => decide (s i)).mono ?_
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨_, ⟨c, hc, rfl⟩, funext fun i => ?_⟩
  rw [Bool.eq_iff_iff, sentenceTheory_eq_true_iff, decide_eq_true_iff]

/-! ### Model classes of infinitary sentences and Vaught's conjecture -/

/-- In a relational language with countably many relation symbols of each arity, a sentence with
countable branching that is thin on $`\mathbb{N}` has countable {lean}`n`-type spectrum on
{lean}`modelsOf (V := ℕ) φ` for every fragment with countable {lean}`n`-slice. -/
theorem IsThinOnNatModels.countable_typeSpectrum [∀ k, Countable (L.Relations k)] [Countable ι]
    {φ : L.SentenceInf ι} (h : IsThinOnNatModels φ) {F : Fragment L}
    (hF : (F.slice n).Countable) :
    (F.typeSpectrum n (modelsOf (V := ℕ) φ)).Countable :=
  h.bfScattered_modelsOf.countable_typeSpectrum hF

/-- In a relational language with countably many relation symbols of each arity, countable fragment
spectra at all arities on {lean}`modelsOf (V := ℕ) φ` make {lean}`φ` thin on $`\mathbb{N}`, with no
countability assumption on the branching index {lean}`ι`. -/
theorem isThinOnNatModels_of_countable_typeSpectrum [∀ k, Countable (L.Relations k)]
    {φ : L.SentenceInf ι}
    (hspec : ∀ F : Fragment L,
      (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
        ∀ m : ℕ, (F.typeSpectrum m (modelsOf (V := ℕ) φ)).Countable) :
    IsThinOnNatModels φ :=
  isThinOnNatModels_iff_isThinOn.2 (isThinOn_of_countable_typeSpectrum hspec)

/-- *Classical scatteredness equals thinness on $`\mathbb{N}`.* For an infinitary sentence with
countable branching in a relational language with countably many relation symbols of each arity,
absence of a nonempty perfect set of pairwise non-isomorphic models on $`\mathbb{N}` is equivalent
to countability of
$`\operatorname{typeSpectrum}_F(n, \operatorname{modelsOf}_{\mathbb{N}}(\varphi))` for every
countable fragment $`F` and every arity $`n`. -/
theorem isThinOnNatModels_iff_countable_typeSpectrum [∀ k, Countable (L.Relations k)] [Countable ι]
    {φ : L.SentenceInf ι} :
    IsThinOnNatModels φ ↔
      ∀ F : Fragment L,
        (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
          ∀ n : ℕ, (F.typeSpectrum n (modelsOf (V := ℕ) φ)).Countable :=
  bfScattered_modelsOf_iff_isThinOnNatModels.symm.trans bfScattered_iff_countable_typeSpectrum

/-- *Thin sentences are the scattered ones.* In a relational language with countably many relation
symbols of each arity, an $`L_{\omega_1\omega}` sentence {lean}`φ` is thin on $`\mathbb{N}` if and
only if, for every countable fragment $`F` containing {lean}`φ` and every arity $`n`, its models on
$`\mathbb{N}` realize only countably many $`F`-types of arity $`n`: Morley's definition of a
scattered sentence, for models on $`\mathbb{N}`. -/
theorem isThinOnNatModels_iff_forall_mem_countable_typeSpectrum [∀ k, Countable (L.Relations k)]
    {φ : L.Sentenceω} :
    IsThinOnNatModels φ ↔
      ∀ F : Fragment L, (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
        (⟨0, φ⟩ : Σ m, L.BoundedFormulaω Empty m) ∈ F →
          ∀ n : ℕ, (F.typeSpectrum n (modelsOf (V := ℕ) φ)).Countable := by
  refine isThinOnNatModels_iff_countable_typeSpectrum.trans
    ⟨fun h F hF _ n => h F hF n, fun h F hF n => ?_⟩
  -- Enlarge `F` by the fragment of `φ`; the spectrum of `F` is a restriction of the larger one.
  have hB : ((F ⊔ Fragment.ofSentence φ : Fragment L) :
      Set (Σ m, L.BoundedFormulaω Empty m)).Countable := by
    rw [Fragment.coe_sup]
    exact hF.union (Fragment.ofSentence_countable φ)
  exact Fragment.countable_typeSpectrum_of_le le_sup_left
    (h _ hB (Fragment.mem_sup.2 (.inr (Fragment.mem_ofSentence φ))) n)

/-- In a relational language with countably many relation symbols of each arity, countable fragment
spectra on $`\mathbb{N}` and on every finite carrier {forward_lean}`Fin d` rule out a perfect set of
pairwise non-isomorphic countable models, with no countability hypothesis on {lean}`ι`. -/
theorem not_hasPerfectlyManyCountableModels_of_countable_typeSpectrum
    [∀ k, Countable (L.Relations k)] {φ : L.SentenceInf ι}
    (hℕ : ∀ F : Fragment L,
      (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
        ∀ n : ℕ, (F.typeSpectrum n (modelsOf (V := ℕ) φ)).Countable)
    (hfin : ∀ d : ℕ, ∀ F : Fragment L,
      (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
        ∀ n : ℕ, (F.typeSpectrum n (modelsOf (V := Fin d) φ)).Countable) :
    ¬ HasPerfectlyManyCountableModels φ :=
  not_hasPerfectlyManyCountableModels_iff.2
    ⟨isThinOnNatModels_of_countable_typeSpectrum hℕ,
      fun d => isThinOn_of_countable_typeSpectrum (hfin d)⟩

/-- For an infinitary sentence with countable branching in a countable relational vocabulary,
{lean}`φ` has no perfect set of pairwise non-isomorphic countable models if and only if every
countable fragment has countable type spectra on {lean}`modelsOf (V := ℕ) φ` and on each
$`\operatorname{modelsOf}_{\operatorname{Fin}(d)}(\varphi)`. Both tiers are needed: a sentence
asserting that the carrier is a singleton in a language with countably many unary predicates has
empty spectra on $`\mathbb{N}` and continuum many models on {lean}`Fin 1`. -/
theorem not_hasPerfectlyManyCountableModels_iff_countable_typeSpectrum
    [∀ k, Countable (L.Relations k)] [Countable ι] {φ : L.SentenceInf ι} :
    ¬ HasPerfectlyManyCountableModels φ ↔
      (∀ F : Fragment L,
        (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
          ∀ n : ℕ, (F.typeSpectrum n (modelsOf (V := ℕ) φ)).Countable) ∧
        ∀ d : ℕ, ∀ F : Fragment L,
          (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
            ∀ n : ℕ, (F.typeSpectrum n (modelsOf (V := Fin d) φ)).Countable := by
  rw [not_hasPerfectlyManyCountableModels_iff, isThinOnNatModels_iff_countable_typeSpectrum]
  exact and_congr_right' <| forall_congr' fun d =>
    isThinOn_iff_countable_typeSpectrum (measurableSet_modelsOf φ)

/-- In a relational language with countably many relation symbols of each arity, countable fragment
spectra on $`\mathbb{N}` and on each {forward_lean}`Fin d` bound the total number of countable
models (finite models included) by {lean}`ℵ₁`, with no countability hypothesis on the branching
index {lean}`ι`. -/
theorem countableModelCount_le_aleph_one_of_countable_typeSpectrum
    [∀ k, Countable (L.Relations k)] {φ : L.SentenceInf ι}
    (hℕ : ∀ F : Fragment L,
      (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
        ∀ n : ℕ, (F.typeSpectrum n (modelsOf (V := ℕ) φ)).Countable)
    (hfin : ∀ d : ℕ, ∀ F : Fragment L,
      (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
        ∀ n : ℕ, (F.typeSpectrum n (modelsOf (V := Fin d) φ)).Countable) :
    countableModelCount φ ≤ ℵ₁ := by
  have hfin_le (d : ℕ) : #(Quotient (isoSetoidOn (Fin d) φ)) ≤ ℵ₀ := by
    let C := modelsOf (V := Fin d) φ
    have : Countable (Quotient (@bfTupleSetoid L _ C (fun _ => Fin d)
        (fun c => c.val.toStructure) (0 : Ordinal.{0}) d)) :=
      countable_quotient_bfTupleSetoid_of_countable_typeSpectrum (hfin d) (Ordinal.omega_pos 1) d
    have : Countable C := Function.Injective.countable
      (f := fun c : C => Quotient.mk (@bfTupleSetoid L _ C (fun _ => Fin d)
        (fun c => c.val.toStructure) (0 : Ordinal.{0}) d) ⟨c, id⟩)
      fun c₁ c₂ hq => Subtype.ext <| RelationalConfiguration.ext fun a => by
        have hbf := (@bfTupleSetoid_apply L _ C (fun _ => Fin d) (fun c => c.val.toStructure)
          (0 : Ordinal.{0}) d ⟨c₁, id⟩ ⟨c₂, id⟩).1 (Quotient.exact hq)
        have hsat := (@BFEquiv.zero L _ (Fin d) (Fin d) c₁.val.toStructure c₂.val.toStructure d
          id id).1 hbf
        induction a using Atom.induction_atom with
        | h R x =>
          rw [Bool.eq_iff_iff, ← toStructure_relMap, ← toStructure_relMap]
          exact @SameAtomicType.rel_iff L d (Fin d) (Fin d) c₁.val.toStructure c₂.val.toStructure _
            id id hsat _ R x
    exact mk_le_aleph0
  simpa only [mul_eq_self le_rfl, add_eq_left (aleph0_le_aleph 1) (aleph0_le_aleph 1)] using
    countableModelCount_le_add_aleph0_mul
      (mk_isoClasses_le_aleph_one_of_countable_typeSpectrum hℕ) hfin_le

/-- *The classical scattered-sentence formulation of Vaught's conjecture.* Vaught's perfect-set
conjecture for all countable models is equivalent, without the continuum hypothesis, to countability
of $`\operatorname{Quotient}(\operatorname{isoSetoidOn}(\mathbb{N}, \varphi))` for every
$`L_{\omega_1\omega}` sentence $`\varphi` whose countable fragments all realize only countably many
$`n`-types on $`\operatorname{modelsOf}_{\mathbb{N}}(\varphi)`. -/
theorem vaughtConjecture_iff_countable_typeSpectrum :
    VaughtConjecture ↔
      ∀ (L : Language.{0, 0}) [L.IsRelational] [Countable (Σ k, L.Relations k)] (φ : L.Sentenceω),
        (∀ F : Fragment L,
          (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
            ∀ n : ℕ, (F.typeSpectrum n (modelsOf (V := ℕ) φ)).Countable) →
          Countable (Quotient (isoSetoidOn ℕ φ)) := by
  rw [vaughtConjecture_iff_bfScattered]
  exact forall_congr' fun L => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun φ => imp_congr_left bfScattered_iff_countable_typeSpectrum

/-- Under {lean}`ℵ₁ < 𝔠`, the cardinal Vaught conjecture is likewise equivalent to countability of
$`\operatorname{Quotient}(\operatorname{isoSetoidOn}(\mathbb{N}, \varphi))` for every
$`L_{\omega_1\omega}` sentence whose countable fragments all have countable type spectra on
$`\operatorname{modelsOf}_{\mathbb{N}}(\varphi)`. -/
theorem cardinalVaughtConjecture_iff_countable_typeSpectrum (hc : ℵ₁ < (𝔠 : Cardinal.{0})) :
    CardinalVaughtConjecture ↔
      ∀ (L : Language.{0, 0}) [L.IsRelational] [Countable (Σ k, L.Relations k)] (φ : L.Sentenceω),
        (∀ F : Fragment L,
          (F : Set (Σ m, L.BoundedFormulaω Empty m)).Countable →
            ∀ n : ℕ, (F.typeSpectrum n (modelsOf (V := ℕ) φ)).Countable) →
          Countable (Quotient (isoSetoidOn ℕ φ)) :=
  (cardinalVaughtConjecture_iff_vaughtConjecture hc).trans
    vaughtConjecture_iff_countable_typeSpectrum

end TauCeti
