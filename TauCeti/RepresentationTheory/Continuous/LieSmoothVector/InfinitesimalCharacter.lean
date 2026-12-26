/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Enveloping
import scripts.DocRoles

set_option doc.verso true

/-!
# Infinitesimal characters of smooth vectors

Let $`\pi` be a continuous representation of a real Lie group $`G` on a real normed space $`V`, with
coefficients in a commutative ring $`R` (for instance $`R = \mathbb{C}`), and let
$`\mathfrak{g} = R \otimes_{\mathbb{R}} \operatorname{Lie}(G)` be the base change of the real Lie
algebra of left-invariant derivations. By
{module}`TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Enveloping`, the smooth vectors
$`\operatorname{lieSmoothVectors}(I, \pi)` are a Lie module over $`\mathfrak{g}`
({name}`ContRepresentation.instLieModuleTensorProductLieSmoothVectors`), with
$`\lbrack x, v \rbrack = d\pi(x)\, v`, and its representation of $`U(\mathfrak{g})` is the
enveloping action {name}`ContRepresentation.lieSmoothVectorsBaseChangeEnvelopingAction` applied to I
and π ({name}`ContRepresentation.representation_lieSmoothVectors`).

So the infinitesimal-character API of
{module}`TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic` applies to smooth
vectors: $`\pi` *has infinitesimal character* $`\chi`, an $`R`-algebra homomorphism
$`Z(U(\mathfrak{g})) \to R`, when every central element $`z` acts on the smooth vectors by the
scalar $`\chi z` ({forward}`ContRepresentation.hasInfinitesimalCharacter_lieSmoothVectors_iff`), and
it is *generalized $`\chi`-finite* when every smooth vector is annihilated by some power of
$`\ker \chi` ({forward}`ContRepresentation.isGeneralizedCharacterFinite_lieSmoothVectors_iff`).
Uniqueness, passage to Lie submodules and quotients, duals and the generalized eigenspace come from
that file.

## Main results

* {forward}`ContRepresentation.hasInfinitesimalCharacter_lieSmoothVectors_iff`,
  {forward}`ContRepresentation.isGeneralizedCharacterFinite_lieSmoothVectors_iff`: the two
  predicates in terms of the enveloping action on smooth vectors.

## References

* Bernstein, Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_, §4.1.
-/

public section

noncomputable section

open Manifold TauCeti.UniversalEnvelopingAlgebra
open scoped ContDiff Manifold TensorProduct

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Module R V] (π : ContRepresentation R G V)
  [Algebra ℝ R] [IsScalarTower ℝ R V] [ContinuousConstSMul R V]

/-- *Infinitesimal character of a representation*: {lean}`π` has infinitesimal character {lean}`χ`
on its smooth vectors exactly when every central element $`z` of $`U(\mathfrak{g})` acts on them by
$`\chi z`. -/
theorem hasInfinitesimalCharacter_lieSmoothVectors_iff
    {χ : Subalgebra.center R
      (_root_.UniversalEnvelopingAlgebra R (R ⊗[ℝ] LeftInvariantDerivation I G)) →ₐ[R] R} :
    HasInfinitesimalCharacter R (R ⊗[ℝ] LeftInvariantDerivation I G) (lieSmoothVectors I π) χ ↔
      ∀ (z : Subalgebra.center R
        (_root_.UniversalEnvelopingAlgebra R (R ⊗[ℝ] LeftInvariantDerivation I G))) v,
        lieSmoothVectorsBaseChangeEnvelopingAction I π z v = χ z • v := by
  simp only [hasInfinitesimalCharacter_iff, centralAction_apply, representation_lieSmoothVectors]

/-- *Generalized infinitesimal character of a representation*: {lean}`π` is generalized
{lean}`χ`-finite on its smooth vectors exactly when every smooth vector is annihilated by some power
of $`\ker \chi`. -/
theorem isGeneralizedCharacterFinite_lieSmoothVectors_iff
    {χ : Subalgebra.center R
      (_root_.UniversalEnvelopingAlgebra R (R ⊗[ℝ] LeftInvariantDerivation I G)) →ₐ[R] R} :
    IsGeneralizedCharacterFinite R (R ⊗[ℝ] LeftInvariantDerivation I G) (lieSmoothVectors I π)
        χ ↔
      ∀ v, ∃ n : ℕ, ∀ z ∈ RingHom.ker (χ : Subalgebra.center R
          (_root_.UniversalEnvelopingAlgebra R (R ⊗[ℝ] LeftInvariantDerivation I G)) →+* R) ^ n,
        lieSmoothVectorsBaseChangeEnvelopingAction I π z v = 0 := by
  rw [isGeneralizedCharacterFinite_iff_generalizedCharacter_eq_top, eq_top_iff]
  simp only [IsMemLE.le_iff_mem_imp_mem, LieSubmodule.mem_top, true_implies,
      mem_generalizedCharacter,
    centralAction_apply, representation_lieSmoothVectors]

end ContRepresentation
