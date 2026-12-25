/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
-- The existence of a base, the rigidity theorem and the independence of the Cartan type from the
-- base are used in proofs only.
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.LinearAlgebra.RootSystem.Weyl.CartanType
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan-Killing classification of rational root systems

Every irreducible reduced crystallographic finite root system over $`\mathbb{Q}` is isomorphic to
the model root system {forward_lean}`TauCeti.DynkinType.rationalRootSystem t` of exactly one valid
Dynkin type $`t` ({forward}`RootPairing.existsUnique_nonempty_equiv_rationalRootSystem`). So
{forward_lean (ns := TauCeti)}`fun t : DynkinType ↦ t.rationalRootSystem` is a bijection from the
valid Dynkin types onto the isomorphism classes of such root systems.

The three ingredients are all available. The combinatorial classification attaches a valid Dynkin
type to every base ({name}`TauCeti.classifiedDynkinType`), and that type does not depend on the base
({name}`TauCeti.HasCartanType.of_base`). The model root systems realize every valid type
({name}`TauCeti.DynkinType.hasCartanType_rationalRootSystem`). Rigidity turns equal types into an
isomorphism ({name}`TauCeti.nonempty_equiv_of_hasCartanType`). A base to start from exists over any
field of characteristic zero ({name}`RootPairing.nonempty_base`).

## Main results

* {forward}`RootPairing.Base.nonempty_equiv_rationalRootSystem_iff`: a rational root system is
  isomorphic to the model of a valid type $`t` exactly when $`t` is the Dynkin type of one, hence of
  every, base.
* {forward}`RootPairing.existsUnique_nonempty_equiv_rationalRootSystem`: *the Cartan-Killing
  classification*, every irreducible reduced crystallographic finite root system over $`\mathbb{Q}`
  is isomorphic to the model root system of a unique valid Dynkin type.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. VI, §4.
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, Ch. III,
  §11 and §12.
-/

public section

namespace RootPairing

open TauCeti

variable {ι M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N} [Finite ι] [Nonempty ι] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible]

/-- *A rational root system is isomorphic to the model of its Dynkin type, and to no other.* The
Dynkin type may be read off any base. -/
theorem Base.nonempty_equiv_rationalRootSystem_iff (b : P.Base)
    {t : DynkinType} (ht : t.Valid) :
    Nonempty (P.Equiv (t.rationalRootSystem ht)) ↔ t = classifiedDynkinType b := by
  refine ⟨fun ⟨e⟩ ↦ ?_, ?_⟩
  · exact (hasCartanType_iff_eq_classifiedDynkinType b ht).mp
      (((DynkinType.hasCartanType_rationalRootSystem t ht).map e.symm).of_base b)
  · rintro rfl
    exact nonempty_equiv_of_hasCartanType b _ _ (hasCartanType_classifiedDynkinType b)
      (DynkinType.hasCartanType_rationalRootSystem _ ht)

variable (P) in
/-- *The Cartan-Killing classification.* Every irreducible reduced crystallographic finite root
system over $`\mathbb{Q}` is isomorphic to the model root system
{forward_lean}`TauCeti.DynkinType.rationalRootSystem t` of a unique valid Dynkin type $`t`. -/
theorem existsUnique_nonempty_equiv_rationalRootSystem :
    ∃! t : DynkinType, ∃ ht : t.Valid, Nonempty (P.Equiv (t.rationalRootSystem ht)) := by
  obtain ⟨b⟩ := RootPairing.nonempty_base P
  exact ⟨classifiedDynkinType b, ⟨valid_classifiedDynkinType b,
    (b.nonempty_equiv_rationalRootSystem_iff _).mpr rfl⟩,
    fun t ⟨ht, he⟩ ↦ (b.nonempty_equiv_rationalRootSystem_iff ht).mp he⟩

end RootPairing
