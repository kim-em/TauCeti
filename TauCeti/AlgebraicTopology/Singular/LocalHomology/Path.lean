/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.IntervalGenerator
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import scripts.DocRoles

set_option doc.verso true

/-!
# Classes of paths in local homology

A path $`\gamma` of $`M` whose endpoints avoid a set $`S` is a map of pairs
$`(I^1, \partial I^1) \to (M, M \setminus S)`, namely {forward}`TauCeti.pathPairHom` applied to
$`\gamma`, so it has a class in the local homology $`H_1(M, M \setminus S)`. This file computes how
the maps of local homology act on these classes: a map induced by a continuous map $`j` sends the
class of $`\gamma` to the class of $`j \circ \gamma`, and a restriction map sends it to the class of
the same path.

## Main results

* {forward}`TauCeti.singularHomologyMap_pathPairHom_localHomologyMap`:
  {name}`TauCeti.localHomologyMap` carries the class of $`\gamma` to the class of $`j \circ \gamma`.
* {forward}`TauCeti.singularHomologyMap_pathPairHom_localHomologyRestriction`:
  {name}`TauCeti.localHomologyRestriction` carries the class of $`\gamma` to the class of $`\gamma`.
-/

public section

open CategoryTheory Limits Set unitInterval

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]

/-- The map of local homology induced by a continuous map $`j : M \to N` carries the class of a path
{lean}`γ` of {lean}`M` to the class of the path $`j \circ \gamma` of {lean}`N`. -/
@[reassoc]
lemma singularHomologyMap_pathPairHom_localHomologyMap (j : C(M, N)) {S : Set M} {T : Set N}
    (h : j ⁻¹' T ⊆ S) (γ : C(I, M)) (h₀ : γ 0 ∈ Sᶜ) (h₁ : γ 1 ∈ Sᶜ) :
    TopPair.singularHomologyMap (pathPairHom (X := TopCat.of M) γ h₀ h₁) R 1 ≫
        localHomologyMap R j h 1 =
      TopPair.singularHomologyMap (pathPairHom (X := TopCat.of N) (B := Tᶜ) (j.comp γ)
        (fun hT ↦ h₀ (h hT)) (fun hT ↦ h₁ (h hT))) R 1 := by
  rw [localHomologyMap_def, ← TopPair.singularHomologyMap_comp, pathPairHom_comp_ofSubsetMap]
  simp only [TopCat.hom_ofHom]

/-- The restriction map of local homology carries the class of a path {lean}`γ` of {lean}`M`
avoiding {lean}`T` to the class of {lean}`γ` as a path avoiding $`S \subseteq T`. -/
@[reassoc]
lemma singularHomologyMap_pathPairHom_localHomologyRestriction {S T : Set M} (h : S ⊆ T)
    (γ : C(I, M)) (h₀ : γ 0 ∈ Tᶜ) (h₁ : γ 1 ∈ Tᶜ) :
    TopPair.singularHomologyMap (pathPairHom (X := TopCat.of M) γ h₀ h₁) R 1 ≫
        localHomologyRestriction R h 1 =
      TopPair.singularHomologyMap (pathPairHom (X := TopCat.of M) (B := Sᶜ) γ
        (compl_subset_compl.2 h h₀) (compl_subset_compl.2 h h₁)) R 1 := by
  rw [localHomologyRestriction_def, ← TopPair.singularHomologyMap_comp]
  exact congrArg (TopPair.singularHomologyMap · R 1) (pathPairHom_comp_ofSubsetMap _ _ _ _ _)

end TauCeti
