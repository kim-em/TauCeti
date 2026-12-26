/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.Semantics
import TauCeti.SecondOrderArithmetic.Syntax.L2
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\omega`-models of second-order arithmetic

This file defines the $`\omega`-model constructor
{forward (full := TauCeti.SecondOrderArithmetic.omegaModel)}`omegaModel` pairing $`\mathbb{N}` with
a nonempty collection {forward_lean (ns := TauCeti.SecondOrderArithmetic)}`S : Set (Set ℕ)` of
subsets of $`\mathbb{N}`, together with the full standard model
{forward (full := TauCeti.SecondOrderArithmetic.stdModel)}`stdModel` $`(\mathbb{N}, P(\mathbb{N}))`.

## Main definitions

* {forward}`TauCeti.SecondOrderArithmetic.omegaModel`: the $`\omega`-model $`(\mathbb{N}, S)` for a
  nonempty {forward_lean (ns := TauCeti.SecondOrderArithmetic)}`S : Set (Set ℕ)`.
* {forward}`TauCeti.SecondOrderArithmetic.stdModel`: the standard model
  $`(\mathbb{N}, P(\mathbb{N}))`.

## References

* S. G. Simpson, _Subsystems of Second Order Arithmetic_, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §I.2.2.
-/

public section

namespace TauCeti.SecondOrderArithmetic

section OmegaModels

/-- The ω-model $`(\mathbb{N}, S)` for any nonempty collection {lean}`S : Set (Set ℕ)`. This
determines only the second-order domain; interpreting {name}`L2`-sentences with standard arithmetic
on $`\mathbb{N}` requires the scoped {name}`L2.instCompatibleArithNat` instance
({syntax command}`open scoped L2`).
-/
def omegaModel (S : Set (Set ℕ)) (hS : S.Nonempty) : SecondOrder.Model ℕ where
  sets := S
  nonempty_sets := hS

@[simp] theorem sets_omegaModel (S : Set (Set ℕ)) (hS : S.Nonempty) :
    (omegaModel S hS).sets = S :=
  (rfl)

theorem mem_sets_omegaModel (S : Set (Set ℕ)) (hS : S.Nonempty) {X : Set ℕ} :
    X ∈ (omegaModel S hS).sets ↔ X ∈ S :=
  (Iff.rfl)

/-- The intended standard model $`(\mathbb{N}, P(\mathbb{N}))`. This determines only the
second-order domain; interpreting {name}`L2`-sentences with standard arithmetic on $`\mathbb{N}`
requires the scoped {name}`L2.instCompatibleArithNat` instance
({syntax command}`open scoped L2`). -/
def stdModel : SecondOrder.Model ℕ :=
  omegaModel Set.univ ⟨∅, Set.mem_univ _⟩

theorem stdModel_def : stdModel = omegaModel Set.univ ⟨∅, Set.mem_univ _⟩ :=
  (rfl)

@[simp] theorem sets_stdModel : stdModel.sets = Set.univ :=
  (rfl)

theorem mem_sets_stdModel (X : Set ℕ) : X ∈ stdModel.sets :=
  Set.mem_univ X

section Witness

open scoped FirstOrder SecondOrder L2

/-- In {name}`stdModel`, every number less than $`2` equals $`0` or $`1`. -/
private theorem stdModel_models_forall_lt_two_eq_zero_or_eq_one :
    stdModel ⊨
      (L2.allLtN (L2.numTerm 2)
        (((&0 =' (0 : L2.Term (Empty ⊕ Fin 1))) ⊔
          (&0 =' (1 : L2.Term (Empty ⊕ Fin 1))) :
          SecondOrder.BareFormula L2 1 0)) : SecondOrder.Sentence L2) := by
  simp [SecondOrder.Sentence.realize_def, Fin.snoc_zero]
  omega

-- The sentence asserting that every element less than `2` is `0` or `1` is satisfiable.
example :
    SecondOrder.Theory.IsSatisfiable
      ({(L2.allLtN (L2.numTerm 2)
        (((&0 =' (0 : L2.Term (Empty ⊕ Fin 1))) ⊔
          (&0 =' (1 : L2.Term (Empty ⊕ Fin 1))) :
          SecondOrder.BareFormula L2 1 0)) : SecondOrder.Sentence L2)} :
        SecondOrder.Theory L2) :=
  SecondOrder.Theory.isSatisfiable_def.mpr
    ⟨ℕ, inferInstance, stdModel, (SecondOrder.Theory.model_singleton_iff _ _).mpr
      stdModel_models_forall_lt_two_eq_zero_or_eq_one⟩

end Witness

end OmegaModels

end TauCeti.SecondOrderArithmetic
