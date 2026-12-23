/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative singular cohomology with coefficients {lean}`ULift ℤ` read in $`\mathbb{Z}`

Relative classes such as Thom classes are built with chain and value coefficients {lean}`ULift ℤ`,
while integral constructions use the coefficients $`\mathbb{Z}`. For a topological pair $`P`,
{forward}`TopPair.uliftIntCoeffMap` changes both the chain coefficients and the values of
$`H^n(P; \operatorname{ULift} \mathbb{Z})` to $`\mathbb{Z}` along the isomorphism
{lean}`ULift ℤ ≅ ℤ` ({name}`TauCeti.uliftIntIso`). It is an isomorphism and commutes with the maps
induced by maps of pairs ({forward}`TopPair.singularCohomologyMap_comp_uliftIntCoeffMap`). Followed
by the map to absolute cohomology, it agrees with reading only the values in $`\mathbb{Z}`, once the
chains are read back with coefficients {lean}`ULift ℤ`
({forward}`TopPair.uliftIntCoeffMap_comp_singularCohomologyπ_comp_singularCohomologyChainCoefficientMap`).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace TopPair

open TauCeti

section Coefficients

variable (P : TopPair.{0}) (n : ℕ)

/-- *Integral coefficients for a relative class.* The map
$`H^n(P; \operatorname{ULift} \mathbb{Z}) \to H^n(P; \mathbb{Z})` changing both the chain
coefficients and the values of relative singular cohomology along the isomorphism
{lean}`ULift ℤ ≅ ℤ` ({name}`TauCeti.uliftIntIso`). It is an isomorphism. -/
def uliftIntCoeffMap :
    P.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ⟶
      P.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n :=
  P.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.inv n ≫
    HomologicalComplex.homologyMap
      ((P.singularChainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ uliftIntIso.hom) n

/-- {name}`TopPair.uliftIntCoeffMap` changes the chain coefficients along {lean}`ℤ ≅ ULift ℤ`, then
the values along {lean}`ULift ℤ ≅ ℤ`. -/
theorem uliftIntCoeffMap_def :
    P.uliftIntCoeffMap n = P.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.inv n ≫
      HomologicalComplex.homologyMap
        ((P.singularChainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ uliftIntIso.hom) n :=
  (rfl)

variable {P n} in
/-- The change to integral coefficients commutes with the maps induced by maps of pairs. -/
@[reassoc]
theorem singularCohomologyMap_comp_uliftIntCoeffMap {P' : TopPair.{0}} (g : P ⟶ P') :
    TopPair.singularCohomologyMap g n ≫ P.uliftIntCoeffMap n =
      P'.uliftIntCoeffMap n ≫ TopPair.singularCohomologyMap g n := by
  simp only [TopPair.uliftIntCoeffMap]
  rw [TopPair.singularCohomologyChainCoefficientMap_naturality_assoc,
    TopPair.singularCohomologyMap_comp_homologyMap_linearYonedaObjMap, Category.assoc]
  -- The two sides differ only in writing the coefficients `ℤ` of the last map as
  -- `𝟙_ (ModuleCat ℤ)` or as `ModuleCat.of ℤ ℤ`, which are equal by definition.
  rfl

/-- *Integral coefficients and absolute cohomology.* Changing a class of
$`H^n(P; \operatorname{ULift} \mathbb{Z})` to integral coefficients, forgetting it to absolute
cohomology and reading the chains back with coefficients {lean}`ULift ℤ` is forgetting it to
absolute cohomology and reading its values in $`\mathbb{Z}`. -/
@[reassoc]
theorem uliftIntCoeffMap_comp_singularCohomologyπ_comp_singularCohomologyChainCoefficientMap :
    P.uliftIntCoeffMap n ≫
        P.singularCohomologyπ (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n ≫
          P.fst.singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) uliftIntIso.hom n =
      P.singularCohomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≫
        P.fst.singularCohomologyValueMap ℤ uliftIntIso.hom n := by
  rw [uliftIntCoeffMap_def, Category.assoc]
  -- The coefficients `ℤ` are written `𝟙_ (ModuleCat ℤ)` in the statement and `ModuleCat.of ℤ ℤ` in
  -- the lemma; they are equal by definition, but `rw` does not match one against the other.
  erw [singularCohomologyπ_comp_singularCohomologyChainCoefficientMap P ℤ (ModuleCat.of ℤ ℤ)
    uliftIntIso.hom n]
  rw [homologyMap_linearYonedaObjMap_comp_singularCohomologyChainCoefficientMap_assoc P ℤ
      uliftIntIso.hom uliftIntIso.hom n,
    ← singularCohomologyChainCoefficientMap_comp_assoc, Iso.hom_inv_id,
    singularCohomologyChainCoefficientMap_id, Category.id_comp,
    ← singularCohomologyπ_comp_homologyMap_linearYonedaObjMap]

/-- The change to integral coefficients is an isomorphism, with inverse the change back along
{lean}`ℤ ≅ ULift ℤ`. -/
instance : IsIso (P.uliftIntCoeffMap n) := by
  refine ⟨⟨HomologicalComplex.homologyMap
      ((P.singularChainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ uliftIntIso.inv) n ≫
      P.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.hom n, ?_, ?_⟩⟩
  · simp only [TopPair.uliftIntCoeffMap, Category.assoc]
    rw [← HomologicalComplex.homologyMap_comp_assoc, ← ChainComplex.linearYonedaObjMap_comp,
      Iso.hom_inv_id, ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_id,
      Category.id_comp, ← TopPair.singularCohomologyChainCoefficientMap_comp, Iso.hom_inv_id,
      TopPair.singularCohomologyChainCoefficientMap_id]
  · simp only [TopPair.uliftIntCoeffMap, Category.assoc]
    rw [← TopPair.singularCohomologyChainCoefficientMap_comp_assoc, Iso.inv_hom_id,
      TopPair.singularCohomologyChainCoefficientMap_id, Category.id_comp,
      ← HomologicalComplex.homologyMap_comp, ← ChainComplex.linearYonedaObjMap_comp,
      Iso.inv_hom_id, ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_id]
    -- Both sides are the identity of `Hⁿ(P; ℤ)`, with `ℤ` written as `ModuleCat.of ℤ ℤ` on the
    -- left and as `𝟙_ (ModuleCat ℤ)` on the right; the two are equal by definition.
    rfl

end Coefficients

end TopPair
