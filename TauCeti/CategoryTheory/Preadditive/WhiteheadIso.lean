/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
import scripts.DocRoles

set_option doc.verso true

/-!
# Whitehead's isomorphism of a binary biproduct

Whitehead's lemma says that for an invertible matrix $`u` the block matrix
$`\operatorname{diag}(u, u^{-1})` is a product of elementary matrices. Its categorical form, for
objects $`X`, $`Y` of a preadditive category with binary biproducts and morphisms
$`b : X \longrightarrow Y`, $`c : Y \longrightarrow X`, is the isomorphism

```
Biprod.whiteheadIso b c : X ⊞ Y ≅ Y ⊞ X,
```

the composite of the unipotent isomorphisms with off-diagonal entries $`c`, $`-b`, $`c`, the sign
$`\mathbb{1} \boxplus -\mathbb{1}` and the braiding. It is an isomorphism for *all* $`b` and $`c`,
and its matrix is

```
( b            𝟙 - b ≫ c         )
( c ≫ b - 𝟙   c + (c - c ≫ b ≫ c) ),
```

so that it is the diagonal {name (full := CategoryTheory.Limits.biprod.map)}`biprod.map` of $`b` and
$`c` as soon as $`b` and $`c` are mutually inverse
({forward (full := CategoryTheory.Biprod.whiteheadIso_hom_eq_biprod_map)}`Biprod.whiteheadIso_hom_eq_biprod_map`).
The point of the explicit formula is that it can be transported along an additive functor $`F`: when
$`F(b)` and $`F(c)` are mutually inverse but $`b` and $`c` are not, $`F` still sends
{forward (full := CategoryTheory.Biprod.whiteheadIso)}`Biprod.whiteheadIso` of $`b` and $`c` to the
diagonal isomorphism with entries $`F(b)` and $`F(c)`. For a full additive functor every isomorphism
$`F X \cong F Y` has this form, so its diagonal sum with its inverse lifts to an isomorphism
$`X \boxplus Y \cong Y \boxplus X`. This is the step behind the stable equality criterion of the
relative Grothendieck group of a full functor.

## Main definitions

* {forward}`CategoryTheory.Biprod.whiteheadIso` of $`b` and $`c`: the isomorphism
  $`X \boxplus Y \cong Y \boxplus X` above.

## Main results

* {forward}`CategoryTheory.Biprod.whiteheadIso_hom`,
  {forward}`CategoryTheory.Biprod.whiteheadIso_inv`: its matrix and the matrix of its inverse.
* {forward}`CategoryTheory.Biprod.whiteheadIso_hom_fst`,
  {forward}`CategoryTheory.Biprod.whiteheadIso_hom_snd`: its two components, and
  {forward}`CategoryTheory.Biprod.whiteheadIso_inv_fst`,
  {forward}`CategoryTheory.Biprod.whiteheadIso_inv_snd` those of its inverse.
* {forward}`CategoryTheory.Biprod.whiteheadIso_hom_eq_biprod_map`: it is
  {name (full := CategoryTheory.Limits.biprod.map)}`biprod.map` of $`b` and $`c` when $`b` and $`c`
  are mutually inverse.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Chapter III, Lemma 1.3.3
  (Whitehead's lemma), and Chapter II, Exercise 2.17, where it is used for the relative group of
  a cofinal functor.
-/

public section

namespace CategoryTheory

open CategoryTheory.Limits CategoryTheory.Preadditive

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] {X Y : C}

namespace Biprod

/-- The sign isomorphism $`\mathbb{1} \boxplus -\mathbb{1}` of a binary biproduct. -/
private noncomputable def negSnd (X Y : C) : X ⊞ Y ≅ X ⊞ Y where
  hom := biprod.map (𝟙 X) (-𝟙 Y)
  inv := biprod.map (𝟙 X) (-𝟙 Y)

/-- *Whitehead's isomorphism.* For arbitrary morphisms $`b : X \longrightarrow Y` and
$`c : Y \longrightarrow X`, the isomorphism {lean}`X ⊞ Y ≅ Y ⊞ X` obtained by composing the
unipotent isomorphisms with off-diagonal entries {lean}`c`, $`-b` and {lean}`c`, the sign
$`\mathbb{1} \boxplus -\mathbb{1}` and the braiding. Its matrix is
{lean}`CategoryTheory.Biprod.ofComponents b (𝟙 _ - b ≫ c) (c ≫ b - 𝟙 _) (c + (c - c ≫ b ≫ c))`
({forward}`CategoryTheory.Biprod.whiteheadIso_hom`); when {lean}`b` and {lean}`c` are mutually
inverse it is {lean}`biprod.map b c`
({forward}`CategoryTheory.Biprod.whiteheadIso_hom_eq_biprod_map`). -/
noncomputable def whiteheadIso (b : X ⟶ Y) (c : Y ⟶ X) : X ⊞ Y ≅ Y ⊞ X :=
  unipotentLower c ≪≫ unipotentUpper (-b) ≪≫ unipotentLower c ≪≫ negSnd X Y ≪≫
    biprod.braiding X Y

/-- The matrix of Whitehead's isomorphism. -/
theorem whiteheadIso_hom (b : X ⟶ Y) (c : Y ⟶ X) :
    (whiteheadIso b c).hom =
      ofComponents b (𝟙 X - b ≫ c) (c ≫ b - 𝟙 Y) (c + (c - c ≫ b ≫ c)) := by
  have hneg : (negSnd X Y).hom = ofComponents (𝟙 X) 0 0 (-𝟙 Y) := by ext <;> simp [negSnd]
  have hbraid : (biprod.braiding X Y).hom = ofComponents 0 (𝟙 X) (𝟙 Y) 0 := by ext <;> simp
  simp only [whiteheadIso, Iso.trans_hom, unipotentLower_hom, unipotentUpper_hom, hneg, hbraid,
    ofComponents_comp]
  congr 1 <;> simp <;> abel

/-- The matrix of the inverse of Whitehead's isomorphism. -/
theorem whiteheadIso_inv (b : X ⟶ Y) (c : Y ⟶ X) :
    (whiteheadIso b c).inv =
      ofComponents (c + (c - c ≫ b ≫ c)) (c ≫ b - 𝟙 Y) (𝟙 X - b ≫ c) b := by
  have hneg : (negSnd X Y).inv = ofComponents (𝟙 X) 0 0 (-𝟙 Y) := by ext <;> simp [negSnd]
  have hbraid : (biprod.braiding X Y).inv = ofComponents 0 (𝟙 Y) (𝟙 X) 0 := by ext <;> simp
  simp only [whiteheadIso, Iso.trans_inv, unipotentLower_inv, unipotentUpper_inv, hneg, hbraid,
    ofComponents_comp]
  congr 1 <;> simp <;> abel

/-- The first component of Whitehead's isomorphism. -/
@[reassoc (attr := simp)]
theorem whiteheadIso_hom_fst (b : X ⟶ Y) (c : Y ⟶ X) :
    (whiteheadIso b c).hom ≫ biprod.fst = biprod.fst ≫ b + biprod.snd ≫ (c ≫ b - 𝟙 Y) := by
  rw [whiteheadIso_hom, ofComponents_fst]

/-- The second component of Whitehead's isomorphism. -/
@[reassoc (attr := simp)]
theorem whiteheadIso_hom_snd (b : X ⟶ Y) (c : Y ⟶ X) :
    (whiteheadIso b c).hom ≫ biprod.snd =
      biprod.fst ≫ (𝟙 X - b ≫ c) + biprod.snd ≫ (c + (c - c ≫ b ≫ c)) := by
  rw [whiteheadIso_hom, ofComponents_snd]

/-- The first component of the inverse of Whitehead's isomorphism. -/
@[reassoc (attr := simp)]
theorem whiteheadIso_inv_fst (b : X ⟶ Y) (c : Y ⟶ X) :
    (whiteheadIso b c).inv ≫ biprod.fst =
      biprod.fst ≫ (c + (c - c ≫ b ≫ c)) + biprod.snd ≫ (𝟙 X - b ≫ c) := by
  rw [whiteheadIso_inv, ofComponents_fst]

/-- The second component of the inverse of Whitehead's isomorphism. -/
@[reassoc (attr := simp)]
theorem whiteheadIso_inv_snd (b : X ⟶ Y) (c : Y ⟶ X) :
    (whiteheadIso b c).inv ≫ biprod.snd = biprod.fst ≫ (c ≫ b - 𝟙 Y) + biprod.snd ≫ b := by
  rw [whiteheadIso_inv, ofComponents_snd]

/-- *Whitehead's lemma.* For mutually inverse {lean}`b` and {lean}`c`, the diagonal isomorphism
{lean}`biprod.map b c : X ⊞ Y ⟶ Y ⊞ X` is Whitehead's isomorphism, a composite of unipotent
isomorphisms, a sign and the braiding. -/
theorem whiteheadIso_hom_eq_biprod_map {b : X ⟶ Y} {c : Y ⟶ X} (hbc : b ≫ c = 𝟙 X)
    (hcb : c ≫ b = 𝟙 Y) : (whiteheadIso b c).hom = biprod.map b c := by
  ext <;> simp [whiteheadIso_hom, hbc, hcb]

end Biprod

end CategoryTheory
