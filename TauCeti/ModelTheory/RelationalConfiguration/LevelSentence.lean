/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Setoid.Basic
public import TauCeti.ModelTheory.RelationalConfiguration.BackAndForth
public import TauCeti.ModelTheory.RelationalConfiguration.ModelsOf
public import TauCeti.ModelTheory.Scott.Formula
public import TauCeti.ModelTheory.Scott.Sentence
import TauCeti.ModelTheory.Scott.Isomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# Back-and-forth levels are model classes

For a configuration $`c` on a countable carrier $`V`, in a relational language with countably many
relation symbols, and a countable ordinal $`\alpha`, the sentence
{forward (full := TauCeti.RelationalConfiguration.scottSentenceAtLevel)}`scottSentenceAtLevel`
$`c\ \alpha` is the canonical Scott formula {name}`TauCeti.scottFormula` of the empty tuple of the
structure decoded from $`c`, read as a sentence. A structure satisfies it exactly when its empty
tuple is back-and-forth equivalent to that of $`c` at depth $`\alpha`. Hence the $`\alpha`-class
$`\{d \mid \operatorname{bfEquivSetoid}(L, V, \alpha, c, d)\}` of $`c` is the model class of
{forward (full := TauCeti.RelationalConfiguration.scottSentenceAtLevel)}`scottSentenceAtLevel`
$`c\ \alpha`, and the model class depends only on that class.

So below $`\omega_1` every back-and-forth class of configurations is cut out by a single sentence of
$`L_{\omega_1\omega}`. Sentence cuts of a model class therefore include its cuts by level classes,
which is what lets counting arguments split a class of countable models along a back-and-forth level
using only sentences, as in the analysis of minimal counterexamples to Vaught's conjecture.

The same holds for isomorphism itself: the canonical Scott sentence {name}`TauCeti.scottSentence` of
the structure decoded from $`c` cuts out the isomorphism class of $`c`, which is its orbit under
relabelling by the permutations of $`V`.

## Main definitions

* {forward}`TauCeti.RelationalConfiguration.scottSentenceAtLevel` $`c\ \alpha`: the Scott formula at
  level $`\alpha` of the empty tuple of the structure decoded from $`c`, as a sentence.

## Main results

* {forward}`TauCeti.RelationalConfiguration.realize_scottSentenceAtLevel`: below $`\omega_1`, a
  structure of any cardinality, in any universe, satisfies
  {forward (full := TauCeti.RelationalConfiguration.scottSentenceAtLevel)}`scottSentenceAtLevel`
  $`c\ \alpha` exactly when its empty tuple is back-and-forth equivalent at depth $`\alpha` to that
  of $`c`.
* {forward}`TauCeti.RelationalConfiguration.modelsOf_scottSentenceAtLevel`: below $`\omega_1`, the
  model class of
  {forward (full := TauCeti.RelationalConfiguration.scottSentenceAtLevel)}`scottSentenceAtLevel`
  $`c\ \alpha` on the carrier of $`c` is the $`\operatorname{bfEquivSetoid}(L, V, \alpha)`-class of
  $`c`.
* {forward}`TauCeti.RelationalConfiguration.modelsOf_scottSentenceAtLevel_eq_iff`: two
  configurations have the same level-$`\alpha` model class exactly when they are
  $`\alpha`-equivalent.
* {forward}`TauCeti.RelationalConfiguration.modelsOf_scottSentence` and
  {forward}`TauCeti.RelationalConfiguration.orbit_eq_modelsOf_scottSentence`: the isomorphism class
  of $`c`, which is its orbit under relabelling, is the model class of the canonical Scott sentence
  of the decoded structure.

## References

* Antonio Montalbán, _Computable Structure Theory: Beyond the Arithmetic_, Part 2, Lemma XII.5
  (level classes are defined by sentences), here in the one-element back-and-forth convention of
  {name}`TauCeti.BFEquiv`.
* The statement follows the source's theorem on the model class of the level Scott sentence in
  Cameron Freer's [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic)
  at checkpoint
  [518a366cba97b1ae8c4dc64a297a396939bc3e0b](https://github.com/cameronfreer/infinitary-logic/commit/518a366cba97b1ae8c4dc64a297a396939bc3e0b),
  [InfinitaryLogic/Descriptive/MinimallyUncountable.lean](https://github.com/cameronfreer/infinitary-logic/blob/518a366cba97b1ae8c4dc64a297a396939bc3e0b/InfinitaryLogic/Descriptive/MinimallyUncountable.lean)
  (Apache-2.0).
-/

public section

universe u v w w' o

open FirstOrder FirstOrder.Language
open scoped Ordinal

namespace TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational] [Countable (Σ k, L.Relations k)]
variable {V : Type w} [Countable V]

/-- The *Scott sentence at level {lean}`α`* of a configuration {lean}`c`: the canonical Scott
formula at level {lean}`α` of the empty tuple of the structure decoded from {lean}`c`, read as a
sentence. Below $`\omega_1` its models are the structures back-and-forth equivalent to {lean}`c` at
depth {lean}`α`. -/
noncomputable def scottSentenceAtLevel (c : RelationalConfiguration L V) (α : Ordinal.{o}) :
    L.Sentenceω :=
  @scottFormula L _ V c.toStructure _ 0 Fin.elim0 α

/-- The Scott sentence at level {lean}`α` of {lean}`c` is the Scott formula of the empty tuple of
the decoded structure. -/
theorem scottSentenceAtLevel_def (c : RelationalConfiguration L V) (α : Ordinal.{o}) :
    c.scottSentenceAtLevel α = @scottFormula L _ V c.toStructure _ 0 Fin.elim0 α :=
  (rfl)

/-- Below $`\omega_1`, a structure of any cardinality, in any universe, satisfies the Scott sentence
at level {lean}`α` of {lean}`c` exactly when its empty tuple is back-and-forth equivalent at depth
{lean}`α` to that of the structure decoded from {lean}`c`. -/
@[simp]
theorem realize_scottSentenceAtLevel (c : RelationalConfiguration L V) {α : Ordinal.{o}}
    (hα : α < ω₁) (N : Type w') [L.Structure N] :
    SentenceInf.Realize (c.scottSentenceAtLevel α) N ↔
      @BFEquiv L _ V N c.toStructure _ α 0 Fin.elim0 Fin.elim0 := by
  rw [scottSentenceAtLevel_def, SentenceInf.realize_def, FormulaInf.realize_def,
    Subsingleton.elim (default : Fin 0 → N) Fin.elim0]
  let := c.toStructure
  exact realize_scottFormula_iff_bfEquiv (Fin.elim0 : Fin 0 → V) (Fin.elim0 : Fin 0 → N) hα

/-- Below $`\omega_1`, a configuration on any carrier lies in the model class of the Scott sentence
at level {lean}`α` of {lean}`c` exactly when the empty tuples of the two decoded structures are
back-and-forth equivalent at depth {lean}`α`. -/
theorem mem_modelsOf_scottSentenceAtLevel (c : RelationalConfiguration L V) {α : Ordinal.{o}}
    (hα : α < ω₁) {W : Type w'} {d : RelationalConfiguration L W} :
    d ∈ modelsOf (c.scottSentenceAtLevel α) ↔
      @BFEquiv L _ V W c.toStructure d.toStructure α 0 Fin.elim0 Fin.elim0 :=
  mem_modelsOf.trans (@realize_scottSentenceAtLevel L _ _ V _ c α hα W d.toStructure)

/-- *Level classes are model classes.* Below $`\omega_1`, the configurations on {lean}`V` satisfying
the Scott sentence at level {lean}`α` of {lean}`c` are exactly those {lean}`α`-equivalent to
{lean}`c`. -/
theorem modelsOf_scottSentenceAtLevel (c : RelationalConfiguration L V) {α : Ordinal.{o}}
    (hα : α < ω₁) :
    modelsOf (c.scottSentenceAtLevel α) = {d | bfEquivSetoid L V α c d} := by
  ext d
  exact (mem_modelsOf_scottSentenceAtLevel c hα).trans bfEquivSetoid_apply.symm

/-- Below $`\omega_1`, a configuration satisfies its own Scott sentence at level {lean}`α`. -/
theorem self_mem_modelsOf_scottSentenceAtLevel (c : RelationalConfiguration L V)
    {α : Ordinal.{o}} (hα : α < ω₁) : c ∈ modelsOf (c.scottSentenceAtLevel α) := by
  rw [modelsOf_scottSentenceAtLevel c hα]
  exact (bfEquivSetoid L V α).refl c

/-- Below $`\omega_1`, two configurations on {lean}`V` have the same level-{lean}`α` model class
exactly when they are {lean}`α`-equivalent, so the model class of {lean}`c.scottSentenceAtLevel α`
depends exactly on the {lean}`α`-class of {lean}`c`. -/
theorem modelsOf_scottSentenceAtLevel_eq_iff {c d : RelationalConfiguration L V}
    {α : Ordinal.{o}} (hα : α < ω₁) :
    modelsOf (V := V) (c.scottSentenceAtLevel α) = modelsOf (d.scottSentenceAtLevel α) ↔
      bfEquivSetoid L V α c d := by
  have hclass (x : RelationalConfiguration L V) :
      {e | bfEquivSetoid L V α x e} = {e | bfEquivSetoid L V α e x} :=
    Set.ext fun _ => Setoid.comm' _
  rw [modelsOf_scottSentenceAtLevel c hα, modelsOf_scottSentenceAtLevel d hα, hclass, hclass]
  exact Setoid.ofPred_rel_eq_iff

/-! ### Orbits are model classes of Scott sentences -/

/-- A configuration on any countable carrier lies in the model class of the canonical Scott
sentence of the structure decoded from {lean}`c` exactly when the two decoded structures are
isomorphic. -/
theorem mem_modelsOf_scottSentence (c : RelationalConfiguration L V) {W : Type w'} [Countable W]
    {d : RelationalConfiguration L W} :
    d ∈ modelsOf (@scottSentence L _ V c.toStructure _ _) ↔
      Nonempty (@Language.Equiv L V W c.toStructure d.toStructure) :=
  mem_modelsOf.trans (@realize_scottSentence_iff L _ _ V c.toStructure _ W d.toStructure _)

/-- The configurations on {lean}`V` satisfying the canonical Scott sentence of the structure decoded
from {lean}`c` are exactly those isomorphic to {lean}`c`. -/
theorem modelsOf_scottSentence (c : RelationalConfiguration L V) :
    modelsOf (@scottSentence L _ V c.toStructure _ _) = {d | isoSetoid L V c d} := by
  ext d
  exact (mem_modelsOf_scottSentence c).trans isoSetoid_apply.symm

/-- *Orbits are model classes.* The orbit of a configuration under relabelling is the model
class of the canonical Scott sentence of its decoded structure. -/
theorem orbit_eq_modelsOf_scottSentence (c : RelationalConfiguration L V) :
    MulAction.orbit (Equiv.Perm V) c = modelsOf (@scottSentence L _ V c.toStructure _ _) := by
  rw [orbit_eq_setOf_isoSetoid, modelsOf_scottSentence]

end TauCeti.RelationalConfiguration
