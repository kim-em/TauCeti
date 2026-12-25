/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely supported abelianization coordinates for free groups

Identifying {forward_lean}`FreeCommGroup ι` with {forward_lean}`Multiplicative (ι →₀ ℤ)`
({name}`FreeCommGroup.equivFinsupp`), this file defines the finitely supported exponent-sum
homomorphism {forward_lean}`(FreeGroup.expSumFinsupp : FreeGroup ι →* Multiplicative (ι →₀ ℤ))` with
kernel {forward_lean}`commutator (FreeGroup ι)` ({forward}`FreeGroup.ker_expSumFinsupp`), and
evaluates the descent {name}`FreeGroup.liftOfIsAbelianization` of pairwise commuting generator
images along {forward (full := FreeGroup.expSumFinsupp)}`expSumFinsupp`. For finite $`\iota`,
{name}`FreeGroup.expSum` is the counterpart with values in
$`\operatorname{Multiplicative}(\iota \to \mathbb{Z})`.
-/

public section

namespace FreeGroup

open TauCeti

/-- The exponent vector in {lean}`Multiplicative (ι →₀ ℤ)` of a word in {lean}`FreeGroup ι`. -/
noncomputable def expSumFinsupp {ι : Type*} : FreeGroup ι →* Multiplicative (ι →₀ ℤ) :=
  (FreeCommGroup.equivFinsupp ι).toMonoidHom.comp Group.Abelianization.of

@[simp]
theorem expSumFinsupp_of {ι : Type*} (i : ι) :
    expSumFinsupp (of i) = Multiplicative.ofAdd (Finsupp.single i 1) :=
  FreeCommGroup.equivFinsupp_of i

/-- Displacement realizes the abelianization of the free group. -/
theorem isAbelianization_expSumFinsupp {ι : Type*} :
    Group.IsAbelianization (expSumFinsupp (ι := ι)) :=
  (Group.Abelianization.isAbelianization_of _).mulEquiv_comp (FreeCommGroup.equivFinsupp ι)

/-- The exponent-sum map {name}`expSumFinsupp` is surjective. -/
theorem expSumFinsupp_surjective {ι : Type*} : Function.Surjective (expSumFinsupp (ι := ι)) :=
  isAbelianization_expSumFinsupp.surjective

/-- The kernel of {name}`expSumFinsupp` is the commutator subgroup of {lean}`FreeGroup ι`. -/
theorem ker_expSumFinsupp {ι : Type*} : (expSumFinsupp (ι := ι)).ker = commutator (FreeGroup ι) :=
  isAbelianization_expSumFinsupp.ker_eq

/-- {name}`liftOfIsAbelianization` along {name}`expSumFinsupp` sends
{lean}`Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))` to {lean}`f i`. -/
@[simp]
theorem liftOfIsAbelianization_expSumFinsupp_single {ι K : Type*} [Group K] (f : ι → K)
    (hf : ∀ i j, Commute (f i) (f j)) (i : ι) :
    liftOfIsAbelianization expSumFinsupp isAbelianization_expSumFinsupp f hf
      (Multiplicative.ofAdd (Finsupp.single i 1)) = f i := by
  rw [← expSumFinsupp_of, liftOfIsAbelianization_apply_of]

end FreeGroup
