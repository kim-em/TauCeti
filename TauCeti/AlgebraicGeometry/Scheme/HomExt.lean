/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
import scripts.DocRoles

set_option doc.verso true

/-!
# Extensionality of scheme morphisms through
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`appLE`

Mathlib's {name}`AlgebraicGeometry.Scheme.Hom.ext` compares two morphisms of schemes with the same
underlying map through their maps {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`app` on
sections, up to an {name}`CategoryTheory.eqToHom` restriction. This file states the same criterion
through the maps {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`appLE`, which avoids that
restriction.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.ext_of_appLE`: two morphisms with the same underlying map
  agree if the map {name}`AlgebraicGeometry.Scheme.Hom.appLE` of $`\varphi` from $`V` to
  $`\psi^{-1}(V)` agrees with the map {name}`AlgebraicGeometry.Scheme.Hom.app` of $`\psi` at $`V`
  for every open $`V`.
* {forward}`AlgebraicGeometry.Scheme.Hom.ext_of_appLE_eq_appLE`: two morphisms with the same
  underlying map agree if their maps {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`appLE`
  agree.
* {forward}`AlgebraicGeometry.Scheme.Hom.appLE_appLE_of_comp_eq`: composing maps
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`appLE` of $`b` and $`a` gives the map
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`appLE` of any $`c` equal to $`a \gg b`.
* {forward}`AlgebraicGeometry.Scheme.Hom.appLE_appLE_eq_app`: composing maps
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`appLE` of $`g` and $`f` gives the map
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`app` of $`f \gg g`, the form in which the
  hypothesis of {forward (full := AlgebraicGeometry.Scheme.Hom.ext_of_appLE)}`ext_of_appLE` arises
  for a composite.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {Y Z : Scheme.{u}} {φ ψ : Y ⟶ Z}

/-- Two morphisms of schemes with the same underlying map agree if their maps on sections agree. -/
theorem ext_of_appLE (hbase : φ.base = ψ.base)
    (h : ∀ V e (x : Γ(Z, V)), φ.appLE V (ψ ⁻¹ᵁ V) e x = ψ.app V x) : φ = ψ := by
  refine Scheme.Hom.ext hbase fun V ↦ ?_
  rw [app_eq_appLE φ, appLE_map]
  ext x
  exact h V _ x

/-- Two morphisms of schemes with the same underlying map agree if their maps on sections agree. -/
theorem ext_of_appLE_eq_appLE (hbase : φ.base = ψ.base)
    (h : ∀ V U e e' (x : Γ(Z, V)), φ.appLE V U e x = ψ.appLE V U e' x) : φ = ψ :=
  ext_of_appLE hbase fun V e x ↦ (h V _ e le_rfl x).trans (by rw [appLE_eq_app])

/-- Pulling a function back along {lean}`b` and then along {lean}`a` is pulling it back along any
{lean}`c` equal to $`a \gg b`. -/
theorem appLE_appLE_of_comp_eq {T : Scheme.{u}} {a : T ⟶ Y} {b : Y ⟶ Z} {c : T ⟶ Z}
    (h : a ≫ b = c) {U : Z.Opens} {V : Y.Opens} {W : T.Opens} (e₁ : V ≤ b ⁻¹ᵁ U)
    (e₂ : W ≤ a ⁻¹ᵁ V) (e₃ : W ≤ c ⁻¹ᵁ U) (r : Γ(Z, U)) :
    a.appLE V W e₂ (b.appLE U V e₁ r) = c.appLE U W e₃ r := by
  subst h
  rw [← CommRingCat.comp_apply, appLE_comp_appLE]

/-- Applying {lean}`g.appLE U V` and then {lean}`f.appLE V ((f ≫ g) ⁻¹ᵁ U)` to a section is applying
{lean}`(f ≫ g).app U`. -/
theorem appLE_appLE_eq_app {X : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens}
    (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : (f ≫ g) ⁻¹ᵁ U ≤ f ⁻¹ᵁ V) (x : Γ(Z, U)) :
    f.appLE V ((f ≫ g) ⁻¹ᵁ U) e₂ (g.appLE U V e₁ x) = (f ≫ g).app U x :=
  (appLE_appLE_of_comp_eq rfl e₁ e₂ le_rfl x).trans (by rw [appLE_eq_app])

end AlgebraicGeometry.Scheme.Hom
