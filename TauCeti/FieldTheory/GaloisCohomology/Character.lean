/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# The character of a quadratic field extension

A quadratic extension $`L/K`, together with an embedding $`\sigma` from $`L` to $`K^{s}` as
$`K`-algebras, cuts out an index-two open subgroup of $`G_K`. Its index-two character gives a class
$`\chi_{L/K} \in H^1(G_K, \mathbb{F}_2)`. Although the subgroup is initially described using
$`\sigma`, quadratic fixing subgroups are normal and therefore independent of the embedding, so the
resulting class is attached to the extension alone.

This is the field-extension form of
{name}`OpenSubgroup.indexTwoCharacterClass`. It is the character used by the index-two exact
sequence and by the norm-of-restriction formula for the Evens norm.

## Main definitions and results

* {forward}`TauCeti.galoisCharacter`: the class $`\chi_{L/K} \in H^1(G_K, \mathbb{F}_2)`.
* {forward}`TauCeti.galoisCharacter_embedding_independent`: the class does not depend on the
  embedding of $`L` into $`K^s`.

## Reference

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Chapter I,
  §§5–6.
-/

public section

noncomputable section

namespace TauCeti

universe u v

variable (K : Type u) [Field K] (L : Type v) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K) [FiniteDimensional K L]

/-- *The quadratic character $`\chi_{L/K}`.* It is the class in $`H^1(G_K, \mathbb{F}_2)` of the
index-two character whose kernel is the subgroup fixing the embedded copy $`\sigma(L)`. -/
def galoisCharacter (hL : Module.finrank K L = 2) :
    continuousCohomology 1 (trivialF2 (AbsoluteGaloisGroup K)) :=
  (galoisSubgroup K L σ).indexTwoCharacterClass
    ((galoisSubgroup_index K L σ).trans hL)

/-- The quadratic character is the index-two character class of the Galois subgroup cut out by
the chosen embedding. -/
theorem galoisCharacter_def (hL : Module.finrank K L = 2) :
    galoisCharacter K L σ hL =
      (galoisSubgroup K L σ).indexTwoCharacterClass
        ((galoisSubgroup_index K L σ).trans hL) :=
  (rfl)

/-- *The quadratic character is independent of the embedding* of $`L` into $`K^{s}` as
$`K`-algebras. -/
theorem galoisCharacter_embedding_independent
    (τ : L →ₐ[K] SeparableClosure K) (hL : Module.finrank K L = 2) :
    galoisCharacter K L σ hL = galoisCharacter K L τ hL := by
  rw [galoisCharacter_def, galoisCharacter_def]
  exact OpenSubgroup.indexTwoCharacterClass_congr
    (galoisSubgroup_eq_of_finrank_eq_two K L σ τ hL) _ _

end TauCeti
