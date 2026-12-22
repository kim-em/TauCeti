/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
import TauCeti.Algebra.Homology.ExactSequence
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology sequence modulo a Serre class

Let $`P` be a Serre class in an abelian category $`C`, and let $`\varphi : S_1 \longrightarrow S_2`
be a morphism of short exact sequences
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` of homological
complexes. The five lemma for the long exact homology sequences holds modulo $`P`: if the component
{name (full := CategoryTheory.ShortComplex.Hom.τ₁)}`τ₁` of $`\varphi` and the component
{name (full := CategoryTheory.ShortComplex.Hom.τ₃)}`τ₃` of $`\varphi` induce isomorphisms modulo
$`P` on homology in degree $`j`, the component
{name (full := CategoryTheory.ShortComplex.Hom.τ₃)}`τ₃` of $`\varphi` is an epimorphism modulo $`P`
in the degree before $`j` and the component {name (full := CategoryTheory.ShortComplex.Hom.τ₁)}`τ₁`
of $`\varphi` a monomorphism modulo $`P` in the degree after $`j`, then the component
{name (full := CategoryTheory.ShortComplex.Hom.τ₂)}`τ₂` of $`\varphi` induces an isomorphism modulo
$`P` in degree $`j` ({forward}`HomologicalComplex.HomologySequence.isoModSerre_homologyMap_τ₂`). For
the class of zero objects this is Tau Ceti's
{name (scope := "TauCeti.Algebra.Homology.HomologySequenceLemmas")}`HomologicalComplex.HomologySequence.isIso_homologyMap_τ₂`,
from {module -checked}`TauCeti.Algebra.Homology.HomologySequenceLemmas`.

The proof passes to the localization of $`C` with respect to $`P`, which is abelian and into which
the localization functor is exact, and applies the four lemmas there to the image of the long
exact sequence. Exactness of that image is the general fact that a functor preserving homology
sends exact sequences to exact sequences ({name}`CategoryTheory.ComposableArrows.Exact.map`, from
{module}`TauCeti.Algebra.Homology.ExactSequence`).

## Main results

* {forward}`HomologicalComplex.HomologySequence.monoModSerre_homologyMap_τ₂`,
  {forward}`HomologicalComplex.HomologySequence.epiModSerre_homologyMap_τ₂`,
  {forward}`HomologicalComplex.HomologySequence.isoModSerre_homologyMap_τ₂`: the four and five
  lemmas modulo a Serre class for the middle map.

## References

* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953),
  258–294, Chapter I.
-/

public section

open CategoryTheory Limits ComposableArrows Abelian

universe v u

namespace HomologicalComplex.HomologySequence

variable {C : Type u} {ι : Type*} [Category.{v} C] [Abelian C] {c : ComplexShape ι}
  {S₁ S₂ : ShortComplex (HomologicalComplex C c)} (φ : S₁ ⟶ S₂)
  (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
  (P : ObjectProperty C) [P.IsSerreClass]

/-- The localization of {lean}`C` with respect to a Serre class {lean}`P` is an exact functor to an
abelian category which sends exactly the monomorphisms and epimorphisms modulo {lean}`P` to
monomorphisms and epimorphisms. -/
private lemma exists_exact_functor :
    ∃ (D : Type u) (_ : Category.{max u v} D) (_ : Abelian D) (L : C ⥤ D) (_ : L.Additive)
      (_ : PreservesFiniteLimits L) (_ : PreservesFiniteColimits L),
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono (L.map f) ↔ P.monoModSerre f) ∧
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Epi (L.map f) ↔ P.epiModSerre f := by
  let L := P.isoModSerre.Q
  let := Localization.preadditive L P.isoModSerre
  have := Localization.functor_additive L P.isoModSerre
  let := ObjectProperty.SerreClassLocalization.abelian L P
  exact ⟨_, _, _, L, inferInstance, ObjectProperty.SerreClassLocalization.preservesFiniteLimits L P,
    ObjectProperty.SerreClassLocalization.preservesFiniteColimits L P,
    fun _ _ ↦ ObjectProperty.SerreClassLocalization.mono_map_iff L P,
    fun _ _ ↦ ObjectProperty.SerreClassLocalization.epi_map_iff L P⟩

include hS₁ hS₂

/-- The map {lean}`φ.τ₂` is a monomorphism modulo a Serre class {lean}`P` on homology in degree
{lean}`j` if {lean}`φ.τ₁` and {lean}`φ.τ₃` are monomorphisms modulo {lean}`P` in degree {lean}`j`
and {lean}`φ.τ₃` is an epimorphism modulo {lean}`P` in the degrees preceding {lean}`j`. -/
lemma monoModSerre_homologyMap_τ₂ (j : ι)
    (h₁ : ∀ i, c.Rel i j → P.epiModSerre (homologyMap φ.τ₃ i))
    (h₂ : P.monoModSerre (homologyMap φ.τ₁ j))
    (h₃ : P.monoModSerre (homologyMap φ.τ₃ j)) :
    P.monoModSerre (homologyMap φ.τ₂ j) := by
  -- Pass to the abelian localization `L`, which is exact.
  obtain ⟨D, _, _, L, _, _, _, hmono, hepi⟩ := exists_exact_functor P
  simp only [← hmono, ← hepi] at h₁ h₂ h₃ ⊢
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    -- The image of the exact sequence `H_i(X₃) ⟶ H_j(X₁) ⟶ H_j(X₂) ⟶ H_j(X₃)`.
    exact mono_of_epi_of_mono_of_mono
      ((L.mapComposableArrows 3).map
        ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS₁ hS₂ i j hij)))
      ((composableArrows₅_exact hS₁ i j hij).δ₀.δ₀.map L)
      ((composableArrows₅_exact hS₂ i j hij).δ₀.δ₀.map L) (h₁ i hij) h₂ h₃
  · -- With no preceding degree, `H_j(X₁) ⟶ H_j(X₂)` is a monomorphism.
    have := hS₂.mono_f
    have := mono_homologyMap_of_mono_of_not_rel S₂.f j (by simpa using hj)
    exact mono_of_mono_of_mono_of_mono ((L.mapComposableArrows 2).map (mapComposableArrows₂ φ j))
      ((composableArrows₂_exact hS₁ j).map L) (Functor.map_mono L (homologyMap S₂.f j)) h₂ h₃

/-- The map {lean}`φ.τ₂` is an epimorphism modulo a Serre class {lean}`P` on homology in degree
{lean}`j` if {lean}`φ.τ₁` and {lean}`φ.τ₃` are epimorphisms modulo {lean}`P` in degree {lean}`j` and
{lean}`φ.τ₁` is a monomorphism modulo {lean}`P` in the degrees following {lean}`j`. -/
lemma epiModSerre_homologyMap_τ₂ (j : ι)
    (h₁ : P.epiModSerre (homologyMap φ.τ₁ j))
    (h₂ : P.epiModSerre (homologyMap φ.τ₃ j))
    (h₃ : ∀ k, c.Rel j k → P.monoModSerre (homologyMap φ.τ₁ k)) :
    P.epiModSerre (homologyMap φ.τ₂ j) := by
  -- Pass to the abelian localization `L`, which is exact.
  obtain ⟨D, _, _, L, _, _, _, hmono, hepi⟩ := exists_exact_functor P
  simp only [← hmono, ← hepi] at h₁ h₂ h₃ ⊢
  by_cases hj : ∃ k, c.Rel j k
  · obtain ⟨k, hjk⟩ := hj
    -- The image of the exact sequence `H_j(X₁) ⟶ H_j(X₂) ⟶ H_j(X₃) ⟶ H_k(X₁)`.
    exact epi_of_epi_of_epi_of_mono
      ((L.mapComposableArrows 3).map
        ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS₁ hS₂ j k hjk)))
      ((composableArrows₅_exact hS₁ j k hjk).δlast.δlast.map L)
      ((composableArrows₅_exact hS₂ j k hjk).δlast.δlast.map L) h₁ h₂ (h₃ k hjk)
  · -- With no following degree, `H_j(X₂) ⟶ H_j(X₃)` is an epimorphism.
    have := hS₁.epi_g
    have := epi_homologyMap_of_epi_of_not_rel S₁.g j (by simpa using hj)
    exact epi_of_epi_of_epi_of_epi ((L.mapComposableArrows 2).map (mapComposableArrows₂ φ j))
      ((composableArrows₂_exact hS₂ j).map L) (Functor.map_epi L (homologyMap S₁.g j)) h₁ h₂

/-- *The five lemma modulo a Serre class for the middle map.* The map {lean}`φ.τ₂` is an isomorphism
modulo a Serre class {lean}`P` on homology in degree {lean}`j` if {lean}`φ.τ₁` and {lean}`φ.τ₃` are
isomorphisms modulo {lean}`P` in degree {lean}`j`, {lean}`φ.τ₃` is an epimorphism modulo {lean}`P`
in the degrees preceding {lean}`j`, and {lean}`φ.τ₁` is a monomorphism modulo {lean}`P` in the
degrees following {lean}`j`. -/
lemma isoModSerre_homologyMap_τ₂ (j : ι)
    (h₁ : ∀ i, c.Rel i j → P.epiModSerre (homologyMap φ.τ₃ i))
    (h₂ : P.isoModSerre (homologyMap φ.τ₁ j))
    (h₃ : P.isoModSerre (homologyMap φ.τ₃ j))
    (h₄ : ∀ k, c.Rel j k → P.monoModSerre (homologyMap φ.τ₁ k)) :
    P.isoModSerre (homologyMap φ.τ₂ j) :=
  ⟨monoModSerre_homologyMap_τ₂ φ hS₁ hS₂ P j h₁ h₂.1 h₃.1,
    epiModSerre_homologyMap_τ₂ φ hS₁ hS₂ P j h₂.2 h₃.2 h₄⟩

end HomologicalComplex.HomologySequence
