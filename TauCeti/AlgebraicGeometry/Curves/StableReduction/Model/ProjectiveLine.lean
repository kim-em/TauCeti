/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Fibers
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective line as a model of the projective line

Let $`R` be a discrete valuation ring with fraction field $`K`. The projective line
$`\mathbb{P}^1_R` is a smooth proper model over $`R` of the projective line $`\mathbb{P}^1_K`: its
generic fibre is $`\mathbb{P}^1_K`, since the formation of $`\mathbb{P}^1` commutes with base change
({name}`TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection`).

## Main definitions

* {forward}`TauCeti.Model.projectiveLine` applied to $`R` and $`K`: the projective line
  $`\mathbb{P}^1_R`, as a model of $`\mathbb{P}^1_K` over $`R`.

## Main results

* {forward}`TauCeti.Model.smoothOfRelativeDimension_projectiveLine` and
  {forward}`TauCeti.Model.isProper_projectiveLine`: this model is smooth of relative dimension one
  and proper.

## References

* Q. Liu, _Algebraic Geometry and Arithmetic Curves_, Oxford University Press, 2002,
  Section 10.1: models of curves.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

universe u

namespace Model

section BaseChange

variable (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]

/-- The identification of the scalar-extended fibre of $`\mathbb{P}^1_R` along $`R \to K` with
$`\mathbb{P}^1_K`, over {lean}`K`. -/
def projectiveLineGenericFiberIso :
    genericFiber R K (AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)) ≅
      Over.mk (AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) :=
  Over.isoMk (AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection R K).isoPullback.symm
    (IsPullback.isoPullback_inv_snd _)

/-- The inverse of the scalar-extended fibre identification is the canonical pullback
isomorphism. -/
lemma projectiveLineGenericFiberIso_inv_left :
    (projectiveLineGenericFiberIso R K).inv.left =
      (AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection R K).isoPullback.hom :=
  (rfl)

end BaseChange

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]

/-- *The projective line $`\mathbb{P}^1_R` as a model of $`\mathbb{P}^1_K`*: its generic fibre is
identified with $`\mathbb{P}^1_K` through the base change of the projective line along $`R \to K`.
-/
def projectiveLine :
    Model R K (AlgebraicGeometry.projectiveLine K)
      (AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) where
  total := AlgebraicGeometry.projectiveLine R
  toBase := AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)
  flat := inferInstance
  locallyOfFinitePresentation := inferInstance
  quasiCompact := inferInstance
  quasiSeparated := inferInstance
  genericFiberIso := projectiveLineGenericFiberIso R K

/-- The total space of the model $`\mathbb{P}^1_R` is the projective line over {lean}`R`. -/
@[simp]
lemma projectiveLine_total : (projectiveLine R K).total = AlgebraicGeometry.projectiveLine R :=
  (rfl)

/-- The structure morphism of the model $`\mathbb{P}^1_R` is that of the projective line over
{lean}`R`. -/
@[simp]
lemma projectiveLine_toBase :
    (projectiveLine R K).toBase =
      eqToHom (projectiveLine_total R K) ≫ (AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)) :=
  (rfl)

/-- The generic fibre of the projective-line model is included by base-change projection. -/
@[simp]
lemma genericι_projectiveLine :
    (projectiveLine R K).genericι =
      AlgebraicGeometry.projectiveLine.baseChangeProjection R K ≫
        eqToHom (projectiveLine_total R K).symm := by
  simp [genericι_def, projectiveLine, projectiveLineGenericFiberIso_inv_left]

/-- The model $`\mathbb{P}^1_R` of $`\mathbb{P}^1_K` is smooth of relative dimension one over
{lean}`R`. -/
instance smoothOfRelativeDimension_projectiveLine :
    SmoothOfRelativeDimension 1 (projectiveLine R K).toBase :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)))

/-- The model $`\mathbb{P}^1_R` of $`\mathbb{P}^1_K` is proper over {lean}`R`. -/
lemma isProper_projectiveLine : (projectiveLine R K).IsProper :=
  inferInstanceAs
    (_root_.AlgebraicGeometry.IsProper (AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)))

end Model

end TauCeti
