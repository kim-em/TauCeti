/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Character
public import TauCeti.RepresentationTheory.SU2.ConjugacyClasses
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of $`\operatorname{SU}(2)` are even on the maximal torus

The Weyl group of $`\operatorname{SU}(2)` computed in
{module}`TauCeti.RepresentationTheory.SU2.Weyl.Basic` inverts the maximal torus: the quarter turn
{forward_lean}`w = !![0, -1; 1, 0]` conjugates $`\operatorname{diag}(z, z^{-1})` to
$`\operatorname{diag}(z^{-1}, z)`. Characters are conjugation invariant, so the character of a
continuous finite-dimensional representation of $`\operatorname{SU}(2)` takes the same value at a
torus element and at its inverse. In the angle parametrisation
$`\theta \mapsto \operatorname{diag}(e^{i\theta}, e^{-i\theta})` this reads
$`\chi(\operatorname{torusExp}(-\theta)) = \chi(\operatorname{torusExp}(\theta))`: the character is
an even function of $`\theta`.

This is the $`W`-invariance, on the maximal torus, of the characters of $`\operatorname{SU}(2)`, and
it is what makes those characters functions of $`\cos \theta`. Off the torus this is subsumed by the
classification of the conjugacy classes of $`\operatorname{SU}(2)` by the trace: a character, being
a class function, is a function of the trace on all of $`\operatorname{SU}(2)`
({forward}`ContRepresentation.character_eq_of_trace_eq`).

## Main results

* {forward}`ContRepresentation.character_torusHom_inv`: the character of a continuous
  finite-dimensional representation of $`\operatorname{SU}(2)` agrees at
  $`\operatorname{diag}(z, z^{-1})` and $`\operatorname{diag}(z^{-1}, z)`.
* {forward}`ContRepresentation.character_torusExp_neg`: read in the angle parametrisation of the
  maximal torus, that character is an even function of the angle.
* {forward}`ContRepresentation.character_eq_of_trace_eq`: that character is a function of the trace.

## References

* D. Bump, _Lie Groups_, 2nd ed., Springer GTM 225 (2013), Chapter 18.
* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter IV.
-/

public section

open TauCeti TauCeti.SU2

namespace ContRepresentation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (π : ContRepresentation ℂ SU2 V) (hπ : Continuous π)

/-- *The character of a continuous representation of $`\operatorname{SU}(2)` is even on the maximal
torus:* its values at $`\operatorname{diag}(z, z^{-1})` and at $`\operatorname{diag}(z^{-1}, z)`
agree, the two being conjugate by the quarter turn. -/
theorem character_torusHom_inv (z : Circle) :
    ContRepresentation.character π hπ (torusHom z⁻¹)
      = ContRepresentation.character π hπ (torusHom z) := by
  rw [← weylElement_conj_torusHom z]
  exact ContRepresentation.character_conj π hπ _ _

/-- The character of a continuous representation of $`\operatorname{SU}(2)`, read in the angle
parametrisation $`\theta \mapsto \operatorname{diag}(e^{i\theta}, e^{-i\theta})` of the maximal
torus, is an even function of {lean}`θ`. This is the sense in which the characters of
$`\operatorname{SU}(2)` are $`W`-invariant functions on the torus. -/
theorem character_torusExp_neg (θ : ℝ) :
    ContRepresentation.character π hπ (torusExp (-θ))
      = ContRepresentation.character π hπ (torusExp θ) := by
  obtain ⟨z, hz⟩ := mem_torus_iff_exists_torusHom.mp (torusExp_mem_torus θ)
  rw [torusExp_neg, ← hz, ← map_inv]
  exact character_torusHom_inv π hπ z

/-- *The character of a continuous finite-dimensional representation of $`\operatorname{SU}(2)` is a
function of the trace*, the trace being a complete conjugacy invariant
({name}`TauCeti.SU2.isConj_iff_trace_eq`). Combined with
{name}`TauCeti.SU2.exists_isConj_torusExp_mem_Icc` this is what lets a character of
$`\operatorname{SU}(2)` be computed from its values
$`\theta \mapsto \chi(\operatorname{diag}(e^{i\theta}, e^{-i\theta}))` on the Weyl chamber
$`[0, \pi]` alone. -/
theorem character_eq_of_trace_eq {g h : SU2}
    (htr : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.trace (h : Matrix (Fin 2) (Fin 2) ℂ)) :
    ContRepresentation.character π hπ g = ContRepresentation.character π hπ h :=
  eq_of_conjInvariant_of_trace_eq
    (fun u g => ContRepresentation.character_conj π hπ g u) htr

end ContRepresentation
