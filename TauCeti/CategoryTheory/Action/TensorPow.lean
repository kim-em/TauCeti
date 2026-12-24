/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor powers of actions on underlying objects

For a monoidal category $`V`, a monoid $`H`, and $`X : \operatorname{Action}(V, H)`, the underlying
object $`\operatorname{tensorPow}(X, n)_V` of the $`n`-th tensor power in
$`\operatorname{Action}(V, H)` agrees definitionally with $`\operatorname{tensorPow}(X_V, n)` at
each concrete $`n`, but not uniformly in a variable $`n : \mathbb{N}` because
{name (full := TauCeti.tensorPow)}`tensorPow` recurses in $`\operatorname{Action}(V, H)` on the
left and in $`V` on the right.

{forward}`Action.tensorPowVIso` constructs the canonical comparison isomorphism
$`\operatorname{tensorPow}(X, n)_V \cong \operatorname{tensorPow}(X_V, n)` by recursion on
$`n` using {name (full := CategoryTheory.MonoidalCategory.whiskerLeftIso)}`whiskerLeftIso`, avoiding
{name (full := CategoryTheory.eqToHom)}`eqToHom` casts. It intertwines the action of $`g : H` on
$`\operatorname{tensorPow}(X, n)` with $`\operatorname{tensorPowMap}(\rho_X(g), n)`, commutes with
{name (full := TauCeti.tensorPowSuccIso)}`tensorPowSuccIso`, and, when $`V` is braided, intertwines
the cyclic shift $`\operatorname{tensorPowShiftIso}(X, n)` with
$`\operatorname{tensorPowShiftIso}(X_V, n)`.

## Main declarations

* {forward}`Action.tensorPowVIso`: the recursive comparison
  $`\operatorname{tensorPow}(X, n)_V \cong \operatorname{tensorPow}(X_V, n)`, with
  {forward}`Action.tensorPowVIso_zero`, {forward}`Action.tensorPowVIso_succ`,
  {forward}`Action.tensorPowVIso_succ_hom`, and {forward}`Action.tensorPowVIso_succ_inv`;
* {forward}`Action.ρ_comp_tensorPowVIso_hom`:
  {forward (full := Action.tensorPowVIso)}`tensorPowVIso` intertwines
  $`\rho_{\operatorname{tensorPow}(X, n)}(g)` with $`\operatorname{tensorPowMap}(\rho_X(g), n)`;
* {forward}`Action.tensorPowSuccIso_hom_comp_tensorPowVIso_hom` and
  {forward}`Action.tensorPowShiftIso_hom_comp_tensorPowVIso_hom`: compatibility of
  {forward (full := Action.tensorPowVIso)}`tensorPowVIso` with
  {name (full := TauCeti.tensorPowSuccIso)}`tensorPowSuccIso` and
  {name (full := TauCeti.tensorPowShiftIso)}`tensorPowShiftIso`.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory TauCeti

namespace Action

variable {V : Type*} [Category* V] [MonoidalCategory V] {H : Type*} [Monoid H]

/-- Recursive comparison isomorphism {lean}`(tensorPow X n).V ≅ tensorPow X.V n` on underlying
objects, built by whiskering without object casts. -/
def tensorPowVIso (X : Action V H) : ∀ n : ℕ, (tensorPow X n).V ≅ tensorPow X.V n
  | 0 => Iso.refl (𝟙_ V)
  | n + 1 => whiskerLeftIso X.V (tensorPowVIso X n)

/-- At $`n = 0`, {name}`tensorPowVIso` is the identity of $`𝟙_V`. -/
@[simp]
theorem tensorPowVIso_zero (X : Action V H) : tensorPowVIso X 0 = Iso.refl (𝟙_ V) :=
  (rfl)

/-- Recursive step of {name}`tensorPowVIso`. -/
theorem tensorPowVIso_succ (X : Action V H) (n : ℕ) :
    tensorPowVIso X (n + 1) = whiskerLeftIso X.V (tensorPowVIso X n) :=
  (rfl)

/-- Forward morphism of {name}`tensorPowVIso` at $`n + 1`. -/
@[simp]
theorem tensorPowVIso_succ_hom (X : Action V H) (n : ℕ) :
    (tensorPowVIso X (n + 1)).hom = X.V ◁ (tensorPowVIso X n).hom :=
  (rfl)

/-- Inverse morphism of {name}`tensorPowVIso` at $`n + 1`. -/
@[simp]
theorem tensorPowVIso_succ_inv (X : Action V H) (n : ℕ) :
    (tensorPowVIso X (n + 1)).inv = X.V ◁ (tensorPowVIso X n).inv :=
  (rfl)

/-- {name}`tensorPowVIso` intertwines the action of {lean}`g` on {lean}`tensorPow X n` with
{name}`tensorPowMap` of the action of {lean}`g` on {lean}`X`. -/
@[reassoc]
theorem ρ_comp_tensorPowVIso_hom (X : Action V H) (g : H) (n : ℕ) :
    ((tensorPow X n).ρ g).asHom ≫ (tensorPowVIso X n).hom =
      (tensorPowVIso X n).hom ≫ tensorPowMap (X.ρ g).asHom n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [tensorPowVIso_succ_hom]
    rw [tensor_ρ, tensorPowMap_succ, tensorHom_def, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ih, MonoidalCategory.whiskerLeft_comp,
      ← whisker_exchange_assoc, ← tensorHom_def]

/-- {name}`tensorPowVIso` commutes with appending a tensor factor on the right via
{name}`tensorPowSuccIso`. -/
@[reassoc]
theorem tensorPowSuccIso_hom_comp_tensorPowVIso_hom (X : Action V H) (n : ℕ) :
    (tensorPowSuccIso X n).hom.hom ≫ (tensorPowVIso X (n + 1)).hom =
      (tensorPowVIso X n).hom ▷ X.V ≫ (tensorPowSuccIso X.V n).hom := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg Hom.hom (tensorPowSuccIso_succ_hom X n)
    simp only [comp_hom, associator_hom_hom, whiskerLeft_hom] at h
    rw [h, tensorPowVIso_succ_hom X (n + 1), Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ih, tensorPowSuccIso_succ_hom X.V n,
      tensorPowVIso_succ_hom]
    monoidal

/-- In a braided monoidal category, {name}`tensorPowVIso` intertwines the cyclic shift on
{lean}`tensorPow X` with the cyclic shift on {lean}`tensorPow X.V`. -/
@[reassoc]
theorem tensorPowShiftIso_hom_comp_tensorPowVIso_hom [BraidedCategory V] (X : Action V H) (n : ℕ) :
    (tensorPowShiftIso X n).hom.hom ≫ (tensorPowVIso X (n + 1)).hom =
      (tensorPowVIso X (n + 1)).hom ≫ (tensorPowShiftIso X.V n).hom := by
  rw [tensorPowShiftIso_hom, tensorPowShiftIso_hom, comp_hom, β_hom_hom, Category.assoc,
    tensorPowSuccIso_hom_comp_tensorPowVIso_hom, tensorPowVIso_succ_hom,
    ← braiding_naturality_right_assoc]

end Action
