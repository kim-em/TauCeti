/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.Topology
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import scripts.DocRoles

set_option doc.verso true

/-!
# The query code of a relational configuration

In a relational vocabulary with countably many symbols of each arity, over a countable carrier $`V`,
the atoms of {forward_lean}`TauCeti.RelationalConfiguration L V` are countable. Fixing the
enumeration of atoms given by {name}`Encodable.ofCountable`, the *query code* of a configuration
$`c` is the sequence
{forward_lean (ns := TauCeti.RelationalConfiguration)}`queryCode c : ℕ → Bool` whose $`n`-th term
is the value of $`c` at the atom that the enumeration decodes from $`n`, and {name}`false` where
decoding fails.

The query code is a closed embedding of the coding space into Cantor space {lean}`ℕ → Bool`. The
decoder need not be injective on the indices where it succeeds, so its range consists of the
sequences that vanish where decoding fails and agree at any two indices decoding to the same atom.
Transferring the tree representation of analytic subsets of Cantor space along it, every analytic
set of configurations is the projection of the body of a tree on {lean}`Bool × ℕ`, read through the
query code. This is how a tree, a countable object, describes an analytic class of countable
structures.

## Main definitions

* {forward}`TauCeti.RelationalConfiguration.queryCode`: the query code of a configuration.

## Main results

* {forward}`TauCeti.RelationalConfiguration.queryCode_encode`: the query code reads the
  configuration at the code of each atom.
* {forward}`TauCeti.RelationalConfiguration.isClosedEmbedding_queryCode` and
  {forward}`TauCeti.RelationalConfiguration.range_queryCode`: the query code is a closed embedding
  into Cantor space, with the stated range.
* {forward}`TauCeti.RelationalConfiguration.exists_tree_of_analyticSet`: the tree representation of
  analytic sets of configurations.

## References

* Alexander S. Kechris, _Classical Descriptive Set Theory_, Graduate Texts in Mathematics 156,
  Springer, 1995, Sections 16.C and 25.A.
* David Marker, _Lectures on infinitary model theory_, Chapter 9, the tree representation of
  $`\Sigma^1_1` sets after Theorem 9.27.
* The query code also appears in the formalization
  [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic)
  ([InfinitaryLogic/Descriptive/QueryCode.lean](https://github.com/cameronfreer/infinitary-logic/blob/main/InfinitaryLogic/Descriptive/QueryCode.lean)),
  for the carrier $`\mathbb{N}`.
-/

public section

open Function Set Topology MeasureTheory Descriptive Descriptive.Tree

namespace TauCeti.RelationalConfiguration

open _root_.FirstOrder (Language)

variable {L : Language} {V : Type*} [∀ n, Countable (L.Relations n)] [Countable V]

/-- The *query code* of a configuration: the sequence reading, at each index {lean}`n`, the value of
the configuration at the atom that {name}`Encodable.ofCountable` decodes from {lean}`n`, and
{name}`false` where decoding fails. -/
noncomputable def queryCode (c : RelationalConfiguration L V) (n : ℕ) : Bool :=
  (@Encodable.decode (Atom L V) (Encodable.ofCountable _) n).elim false c.eval

/-- Unfolding the query code at an index. -/
theorem queryCode_apply (c : RelationalConfiguration L V) (n : ℕ) :
    queryCode c n = (@Encodable.decode (Atom L V) (Encodable.ofCountable _) n).elim false c.eval :=
  (rfl)

/-- At an index decoding to the atom {lean}`a`, the query code reads the configuration at {lean}`a`.
-/
theorem queryCode_of_decode_eq_some {n : ℕ} {a : Atom L V}
    (h : @Encodable.decode (Atom L V) (Encodable.ofCountable _) n = some a)
    (c : RelationalConfiguration L V) : queryCode c n = c.eval a := by
  rw [queryCode_apply, h, Option.elim_some]

/-- At an index where decoding fails, the query code is {name}`false`. -/
theorem queryCode_of_decode_eq_none {n : ℕ}
    (h : @Encodable.decode (Atom L V) (Encodable.ofCountable _) n = none)
    (c : RelationalConfiguration L V) : queryCode c n = false := by
  rw [queryCode_apply, h, Option.elim_none]

/-- The query code reads the configuration at the code of each atom. -/
@[simp]
theorem queryCode_encode (c : RelationalConfiguration L V) (a : Atom L V) :
    queryCode c (@Encodable.encode (Atom L V) (Encodable.ofCountable _) a) = c.eval a :=
  queryCode_of_decode_eq_some (@Encodable.encodek _ (Encodable.ofCountable _) a) c

/-- If there are no atoms, the query code is constantly {name}`false`. -/
theorem queryCode_of_isEmpty [IsEmpty (Atom L V)] (c : RelationalConfiguration L V) :
    queryCode c = fun _ => false :=
  funext fun _ => queryCode_of_decode_eq_none (Option.eq_none_iff_forall_ne_some.2 isEmptyElim) c

/-- Distinct configurations have distinct query codes. -/
theorem queryCode_injective : Injective (queryCode : RelationalConfiguration L V → ℕ → Bool) :=
  fun c d h => ext fun a => by rw [← queryCode_encode c, ← queryCode_encode d, h]

/-- The query code is continuous. -/
@[fun_prop]
theorem continuous_queryCode : Continuous (queryCode : RelationalConfiguration L V → ℕ → Bool) := by
  refine continuous_pi fun n => ?_
  rcases h : @Encodable.decode (Atom L V) (Encodable.ofCountable _) n with _ | a
  · simpa only [queryCode_of_decode_eq_none h] using continuous_const
  · simpa only [queryCode_of_decode_eq_some h] using continuous_eval a

/-- *The query code is a closed embedding* of the coding space into Cantor space. -/
theorem isClosedEmbedding_queryCode :
    IsClosedEmbedding (queryCode : RelationalConfiguration L V → ℕ → Bool) :=
  continuous_queryCode.isClosedEmbedding queryCode_injective

/-- The query code is a measurable embedding into Cantor space. -/
theorem measurableEmbedding_queryCode :
    MeasurableEmbedding (queryCode : RelationalConfiguration L V → ℕ → Bool) :=
  isClosedEmbedding_queryCode.measurableEmbedding

/-- *The range of the query code* consists of the sequences that are {name}`false` where decoding
fails and agree at any two indices decoding to the same atom. -/
theorem range_queryCode :
    range (queryCode : RelationalConfiguration L V → ℕ → Bool) =
      {x | (∀ n, @Encodable.decode (Atom L V) (Encodable.ofCountable _) n = none → x n = false) ∧
        ∀ m n, @Encodable.decode (Atom L V) (Encodable.ofCountable _) m =
          @Encodable.decode (Atom L V) (Encodable.ofCountable _) n → x m = x n} := by
  let := Encodable.ofCountable (Atom L V)
  ext x
  refine ⟨?_, fun ⟨hnone, hsame⟩ => ⟨mk fun a => x (Encodable.encode a), funext fun n => ?_⟩⟩
  · rintro ⟨c, rfl⟩
    exact ⟨fun n h => queryCode_of_decode_eq_none h c, fun m n h => by
      simp only [queryCode_apply, h]⟩
  · rcases h : (Encodable.decode n : Option (Atom L V)) with _ | a
    · rw [queryCode_of_decode_eq_none h, hnone n h]
    · rw [queryCode_of_decode_eq_some h, eval_mk, hsame _ _ ((Encodable.encodek a).trans h.symm)]

/-- *Tree representation of analytic sets of configurations.* Every analytic set {lean}`B` of
configurations is the projection of the body of a tree on {lean}`Bool × ℕ`, read through the query
code: $`c \in B` iff some $`g : \mathbb{N} \to \mathbb{N}` makes
$`n \mapsto (\operatorname{queryCode}(c, n), g(n))` a branch. -/
theorem exists_tree_of_analyticSet {B : Set (RelationalConfiguration L V)} (hB : AnalyticSet B) :
    ∃ T : tree (Bool × ℕ),
      B = {c | ∃ g : ℕ → ℕ, (fun n => (queryCode c n, g n)) ∈ body T} := by
  obtain ⟨T, hT⟩ := exists_tree_of_analyticSet_cantor (hB.image_of_continuous continuous_queryCode)
  refine ⟨T, Set.ext fun c => ?_⟩
  rw [← queryCode_injective.mem_set_image, hT]
  exact Iff.rfl

end TauCeti.RelationalConfiguration
