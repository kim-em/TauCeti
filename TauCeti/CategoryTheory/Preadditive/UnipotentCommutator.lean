/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import scripts.DocRoles

set_option doc.verso true

/-!
# Unipotent automorphisms of a biproduct are stably commutators

In a preadditive category with binary biproducts, the unipotent automorphism
{name (full := CategoryTheory.Biprod.unipotentLower)}`Biprod.unipotentLower` applied to $`r` of
$`X_1 \boxplus X_2`, $`(x_1, x_2) \mapsto (x_1 + r x_2, x_2)`, need not be a commutator of
automorphisms of $`X_1 \boxplus X_2`. After adding a second copy of $`X_2` it is one: on
$`(X_1 \boxplus X_2) \boxplus X_2` it is the commutator of the automorphism adding $`r` of the third
summand to the first and of the automorphism adding the second summand to the third. In matrix
language this is the elementary commutator identity $`e_{12}(r) = [e_{13}(r), e_{32}(1)]`, the
categorical form of the step of Whitehead's lemma used to show that unipotent automorphisms die in
$`K`-groups presented by automorphisms.

## Main results

* {forward}`CategoryTheory.Biprod.unipotentLower_biprod_eq_commutatorElement`: the automorphism
  {name (full := CategoryTheory.Biprod.unipotentLower)}`Biprod.unipotentLower` applied to $`r`,
  taken in a biproduct with the identity $`\mathbb{1}` of $`(X_1 \boxplus X_2) \boxplus X_2` is a
  commutator in $`\operatorname{Aut}((X_1 \boxplus X_2) \boxplus X_2)`.

## References

* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter III,
  Lemma 1.3.2 (the commutator identity for elementary matrices) and Whitehead's Lemma 1.3.3.
-/

public section

namespace CategoryTheory.Biprod

open CategoryTheory.Limits
open scoped commutatorElement

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

/-- After adding a second copy of {lean}`X₂`, the unipotent automorphism
$`(x_1, x_2) \mapsto (x_1 + r x_2, x_2)` of {lean}`X₁ ⊞ X₂` becomes the commutator of the
automorphisms $`(w, x_3) \mapsto (w + \operatorname{inl}(r(x_3)), x_3)` and
$`(w, x_3) \mapsto (w, x_3 + \operatorname{snd}(w))` of {lean}`(X₁ ⊞ X₂) ⊞ X₂`: the identity
$`e_{12}(r) = [e_{13}(r), e_{32}(1)]` for elementary matrices. -/
theorem unipotentLower_biprod_eq_commutatorElement {X₁ X₂ : C} (r : X₂ ⟶ X₁) :
    Aut.of (biprod.mapIso (Biprod.unipotentLower r) (Iso.refl X₂)) =
      ⁅Aut.of (Biprod.unipotentLower (r ≫ biprod.inl : X₂ ⟶ X₁ ⊞ X₂)),
        Aut.of (Biprod.unipotentUpper (biprod.snd : X₁ ⊞ X₂ ⟶ X₂))⁆ := by
  ext : 2
  simp only [commutatorElement_def, Aut.mul_asIso, Aut.inv_asIso, Iso.trans_hom, Iso.symm_hom,
    biprod.mapIso_hom, Iso.refl_hom, Biprod.unipotentUpper_hom, Biprod.unipotentUpper_inv,
    Biprod.unipotentLower_hom, Biprod.unipotentLower_inv]
  ext <;> simp [Biprod.ofComponents]

end CategoryTheory.Biprod
