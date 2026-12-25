/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.IndexCoding
public import TauCeti.ModelTheory.Infinitary.Semantics
import scripts.DocRoles

set_option doc.verso true

/-!
# Coded infinitary connectives

An infinitary formula branches over one fixed carrier $`\kappa`. A conjunction or disjunction
indexed by another type $`\iota` is expressed at $`\kappa` along an index coding
{forward_lean (ns := TauCeti)}`(c : IndexCoding ι κ)`: each index $`k : \kappa` that decodes to
$`i : \iota` carries the $`i`-th branch, and each undecodable index carries a semantically neutral
branch, $`\top` for a conjunction and $`\bot` for a disjunction. Indices that decode to the same
$`i` carry the same branch. The realization of the coded connective is therefore the
$`\iota`-indexed conjunction or disjunction, whatever the coding.

## Main definitions

* {forward}`FirstOrder.Language.BoundedFormulaInf.iInfAlong`: the $`\iota`-indexed conjunction at
  carrier $`\kappa`.
* {forward}`FirstOrder.Language.BoundedFormulaInf.iSupAlong`: the $`\iota`-indexed disjunction at
  carrier $`\kappa`.

## Main results

* {forward}`FirstOrder.Language.BoundedFormulaInf.realize_iInfAlong`: the coded conjunction is
  realized exactly when every branch is.
* {forward}`FirstOrder.Language.BoundedFormulaInf.realize_iSupAlong`: the coded disjunction is
  realized exactly when some branch is.

## References

* Ported from [cameronfreer/infinitary-logic](https://github.com/cameronfreer/infinitary-logic) at
  commit
  [9f82bd572af2d79a043c6bc3f1b745f14e0bcaa4](https://github.com/cameronfreer/infinitary-logic/tree/9f82bd572af2d79a043c6bc3f1b745f14e0bcaa4),
  whose coded connectives are in
  [Mathlib/ModelTheory/Infinitary/Reindex.lean](https://github.com/cameronfreer/mathlib4/blob/346a4bd3f95e8591976c91259badc6d2c300f638/Mathlib/ModelTheory/Infinitary/Reindex.lean)
  in [cameronfreer/mathlib4](https://github.com/cameronfreer/mathlib4) at commit
  [346a4bd3f95e8591976c91259badc6d2c300f638](https://github.com/cameronfreer/mathlib4/tree/346a4bd3f95e8591976c91259badc6d2c300f638).
* Divergences from these sources: the coded connectives have their own module, apart from
  whole-formula transport; their bodies are not exposed and are used through the defining equations
  {forward (full := FirstOrder.Language.BoundedFormulaInf.iInfAlong_def)}`iInfAlong_def` and
  {forward (full := FirstOrder.Language.BoundedFormulaInf.iSupAlong_def)}`iSupAlong_def`; the
  realization laws are derived from the padding laws
  {name (full := TauCeti.IndexCoding.comp_pad)}`IndexCoding.comp_pad`,
  {name (full := TauCeti.IndexCoding.forall_pad_true_iff)}`IndexCoding.forall_pad_true_iff` and
  {name (full := TauCeti.IndexCoding.exists_pad_false_iff)}`IndexCoding.exists_pad_false_iff`.
-/

public section

universe u v u' uι uκ w

namespace FirstOrder

namespace Language

open TauCeti

variable {L : Language.{u, v}} {ι : Type uι} {κ : Type uκ} {α : Type u'} {n : ℕ}

namespace BoundedFormulaInf

/-- The *coded conjunction* of an {lean}`ι`-indexed family at carrier {lean}`κ`, along a coding: an
index decoding to $`i` carries the $`i`-th conjunct, and an undecodable index carries $`\top`. -/
def iInfAlong (c : IndexCoding ι κ) (φs : ι → L.BoundedFormulaInf κ α n) :
    L.BoundedFormulaInf κ α n :=
  .iInf (c.pad ⊤ φs)

/-- The *coded disjunction* of an {lean}`ι`-indexed family at carrier {lean}`κ`, along a coding: an
index decoding to $`i` carries the $`i`-th disjunct, and an undecodable index carries $`\bot`. -/
def iSupAlong (c : IndexCoding ι κ) (φs : ι → L.BoundedFormulaInf κ α n) :
    L.BoundedFormulaInf κ α n :=
  .iSup (c.pad ⊥ φs)

/-- The coded conjunction is the carrier conjunction of the family padded with $`\top`. -/
theorem iInfAlong_def (c : IndexCoding ι κ) (φs : ι → L.BoundedFormulaInf κ α n) :
    iInfAlong c φs = .iInf (c.pad ⊤ φs) := (rfl)

/-- The coded disjunction is the carrier disjunction of the family padded with $`\bot`. -/
theorem iSupAlong_def (c : IndexCoding ι κ) (φs : ι → L.BoundedFormulaInf κ α n) :
    iSupAlong c φs = .iSup (c.pad ⊥ φs) := (rfl)

variable {M : Type w} [L.Structure M] {v : α → M} {xs : Fin n → M}

/-- Realizing a padded family branch by branch is padding the realizations, with the realization
of the default as the new default. -/
private theorem realize_pad (c : IndexCoding ι κ) (d : L.BoundedFormulaInf κ α n)
    (φs : ι → L.BoundedFormulaInf κ α n) (k : κ) :
    (c.pad d φs k).Realize v xs ↔ c.pad (d.Realize v xs) (fun i => (φs i).Realize v xs) k :=
  Iff.of_eq (congrFun (c.comp_pad (fun φ : L.BoundedFormulaInf κ α n => φ.Realize v xs) d φs) k)

/-- *The coded conjunction is realized exactly when every conjunct is.* The padding branches
are $`\top`, which is always realized. -/
@[simp]
theorem realize_iInfAlong {c : IndexCoding ι κ} {φs : ι → L.BoundedFormulaInf κ α n} :
    (iInfAlong c φs).Realize v xs ↔ ∀ i, (φs i).Realize v xs := by
  simp only [iInfAlong_def, realize_iInf, realize_pad, realize_top]
  exact c.forall_pad_true_iff _

/-- *The coded disjunction is realized exactly when some disjunct is.* The padding branches are
$`\bot`, which is never realized. -/
@[simp]
theorem realize_iSupAlong {c : IndexCoding ι κ} {φs : ι → L.BoundedFormulaInf κ α n} :
    (iSupAlong c φs).Realize v xs ↔ ∃ i, (φs i).Realize v xs := by
  simp only [iSupAlong_def, realize_iSup, realize_pad, realize_bot]
  exact c.exists_pad_false_iff _

end BoundedFormulaInf

end Language

end FirstOrder
