/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Congruences of character evaluations modulo the maximal ideal

Let $`O` be a commutative local ring with residue field $`\kappa` and $`G` a commutative group. Two
characters $`\psi_1, \psi_2`, monoid homomorphisms from $`G` to $`O^\times`, whose values at every
group element are congruent modulo the maximal ideal of $`O` induce identical $`O`-algebra (from
$`O[G]` to $`\kappa`) homomorphisms ({forward}`TauCeti.ofId_comp_charEval_eq_of_residue_eq`) and
identical evaluations modulo $`\mathfrak{m}_O`
({forward}`TauCeti.residue_charEval_eq_of_residue_eq`).

## Main results

* {forward}`TauCeti.ofId_comp_charEval_eq_of_residue_eq` and
  {forward}`TauCeti.residue_charEval_eq_of_residue_eq`: characters agreeing modulo $`\mathfrak{m}_O`
  induce equal evaluations on $`O[G]` modulo $`\mathfrak{m}_O`.
-/

public section

namespace TauCeti

section ResidueEq

variable {O G : Type*} [CommRing O] [IsLocalRing O] [CommGroup G]

/-- Two characters whose values at every element of {lean}`G` agree modulo the maximal ideal of
{lean}`O` induce identical {lean}`O`-algebra homomorphisms
{lean}`MonoidAlgebra O G →ₐ[O] IsLocalRing.ResidueField O`. -/
theorem ofId_comp_charEval_eq_of_residue_eq {ψ₁ ψ₂ : G →* Oˣ}
    (h : ∀ g : G, IsLocalRing.residue O (ψ₁ g) = IsLocalRing.residue O (ψ₂ g)) :
    (Algebra.ofId O (IsLocalRing.ResidueField O)).comp ψ₁.charEval =
      (Algebra.ofId O (IsLocalRing.ResidueField O)).comp ψ₂.charEval := by
  apply MonoidAlgebra.algHom_ext
  · intro g
    simpa [IsLocalRing.ResidueField.algebraMap_eq] using h g
  · apply AlgHom.ext; intro a; simp

/-- Two characters whose values at every element of {lean}`G` agree modulo the maximal ideal of
{lean}`O` induce identical evaluations on $`O[G]` modulo the maximal ideal of {lean}`O`. -/
theorem residue_charEval_eq_of_residue_eq {ψ₁ ψ₂ : G →* Oˣ}
    (h : ∀ g : G, IsLocalRing.residue O (ψ₁ g) = IsLocalRing.residue O (ψ₂ g))
    (x : MonoidAlgebra O G) :
    IsLocalRing.residue O (ψ₁.charEval x) = IsLocalRing.residue O (ψ₂.charEval x) := by
  simpa [IsLocalRing.ResidueField.algebraMap_eq] using
    DFunLike.congr_fun (ofId_comp_charEval_eq_of_residue_eq h) x

end ResidueEq

end TauCeti
