/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero

import TauCeti.CategoryTheory.Exact.KernelCokernelPair
import scripts.DocRoles

set_option doc.verso true

/-!
# Additive functions on object properties

Let $`C` be a category with zero morphisms, $`P`, a {name}`CategoryTheory.ObjectProperty` of $`C`, a
property containing a zero object and closed under isomorphisms, and $`v : C \to G` a function into
an abelian group that is additive on short exact sequences whose terms lie in $`P`
({forward}`CategoryTheory.ObjectProperty.IsAdditiveOn`):

$$`v(S.X_2) = v(S.X_1) + v(S.X_3).`

Then $`v` vanishes on every zero object
({forward}`CategoryTheory.ObjectProperty.IsAdditiveOn.eq_zero_of_isZero`), takes equal values on
isomorphic objects in $`P` ({forward}`CategoryTheory.ObjectProperty.IsAdditiveOn.eq_of_iso`), and
reduces a sum over a finset to a single term when all other terms vanish
({forward}`CategoryTheory.ObjectProperty.IsAdditiveOn.eq_sum_of_isZero`).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ObjectProperty

section IsAdditiveOn

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (P : ObjectProperty C)
  {G : Type*} [AddCommGroup G] (v : C → G)

/-- A function $`v : C \to G` into an abelian group is *additive on {lean}`P`* if
{lean}`∀ S : ShortComplex C, v S.X₂ = v S.X₁ + v S.X₃` for every short exact sequence $`S` whose
three terms lie in {lean}`P`.
-/
def IsAdditiveOn : Prop :=
  ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃ →
    v S.X₂ = v S.X₁ + v S.X₃

/-- Characterization of {name}`ObjectProperty.IsAdditiveOn` by short exact sequences in {lean}`P`.
-/
lemma isAdditiveOn_iff :
    P.IsAdditiveOn v ↔
      ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃ →
        v S.X₂ = v S.X₁ + v S.X₃ := Iff.rfl

variable {P v}

/-- Applying additivity on {lean}`P` to a short exact sequence whose terms lie in {lean}`P`. -/
lemma IsAdditiveOn.map_shortExact (hv : P.IsAdditiveOn v) {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : P S.X₁) (h₂ : P S.X₂) (h₃ : P S.X₃) : v S.X₂ = v S.X₁ + v S.X₃ :=
  hv S hS h₁ h₂ h₃

end IsAdditiveOn

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {P : ObjectProperty C}
  [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
  {G : Type*} [AddCommGroup G] {v : C → G}

/-- A function into an abelian group that is additive on short exact sequences in {lean}`P` vanishes
on every zero object, provided {lean}`P` contains zero and is closed under isomorphisms. -/
lemma IsAdditiveOn.eq_zero_of_isZero (hv : P.IsAdditiveOn v) {Z : C} (hZ : IsZero Z) :
    v Z = 0 := by
  have hS : (ShortComplex.mk (𝟙 Z) (𝟙 Z) (hZ.eq_of_src _ _)).ShortExact :=
    { exact := ShortComplex.exact_of_isZero_X₂ _ hZ
      mono_f := inferInstance
      epi_g := inferInstance }
  have hPZ : P Z := P.prop_of_isZero hZ
  exact left_eq_add.mp (hv.map_shortExact hS hPZ hPZ hPZ)

/-- A function into an abelian group that is additive on short exact sequences in {lean}`P` takes
the same value on isomorphic objects in {lean}`P`. -/
lemma IsAdditiveOn.eq_of_iso (hv : P.IsAdditiveOn v) {X Y : C} (e : X ≅ Y) (hX : P X) :
    v X = v Y := by
  obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
  have := hZ.hasZeroObject
  let S : ShortComplex C := ShortComplex.mk e.hom (0 : Y ⟶ Z) (by simp)
  have hpair : TauCeti.IsKernelCokernelPair S :=
    TauCeti.IsKernelCokernelPair.of_isIso_f_of_isZero S hZ
  have := hpair.hasHomology
  have h := hv.map_shortExact hpair.shortExact hX (P.prop_of_iso e hX) hPZ
  dsimp [S] at h
  rw [hv.eq_zero_of_isZero hZ, add_zero] at h
  exact h.symm

/-- If $`f : \iota \to C` vanishes on {lean}`(s : Set ι) \ {k}` and outside {lean}`s` whenever
$`k \notin s`, then {lean}`v (f k)` equals {lean}`∑ x ∈ s, v (f x)`. -/
lemma IsAdditiveOn.eq_sum_of_isZero (hv : P.IsAdditiveOn v) {ι : Type*} (s : Finset ι)
    (f : ι → C) (k : ι)
    (hne : ∀ x ∈ s, x ≠ k → IsZero (f x)) (hnot : k ∉ s → IsZero (f k)) :
    v (f k) = ∑ x ∈ s, v (f x) := by
  classical
  exact (Finset.sum_eq_single k
    (fun x hx hne' ↦ hv.eq_zero_of_isZero (hne x hx hne'))
    (fun hmem ↦ hv.eq_zero_of_isZero (hnot hmem))).symm

end CategoryTheory.ObjectProperty
