/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The covariant derivative read in the chart at the base point

On a manifold modelled on a normed space, a vector field $`Y` has a coordinate representative
$`Y_x = \operatorname{mpullbackWithin}(\mathcal{I}(\mathbb{k}, E), I, (\operatorname{extChartAt}(I, x))^{-1}, Y, \operatorname{range}(I))`
in the extended chart at any point $`x`, and this is the representative with which Mathlib defines
the Lie bracket $`\operatorname{mlieBracket}(I, X, Y, x)`. Differentiating $`Y_x` within
$`\operatorname{range}(I)` at the chart image of $`x`, separately at each base point $`x`, defines a
covariant derivative
{forward (full := TauCeti.Manifold.chartCovariantDerivative)}`chartCovariantDerivative` on the
tangent bundle: additivity and the Leibniz rule only involve the base point, and there the
representative of $`f \cdot Y` is $`(f \circ (\operatorname{extChartAt}(I, x))^{-1}) \cdot Y_x`.

This derivative is in general not continuous in the base point, since the chart changes with it, but
it is torsion free, $`\nabla_X Y - \nabla_Y X = [X, Y]`, because both sides are computed from the
same chart representatives
({forward (full := TauCeti.Manifold.isTorsionFree_chartCovariantDerivative)}`isTorsionFree_chartCovariantDerivative`).
Adding a symmetric endomorphism-valued one-form keeps it torsion free
({name}`CovariantDerivative.isTorsionFree_addOneForm`), so on a Banach manifold, where the
finite-dimensional tensoriality criterion is not available, it is the reference connection from
which connections with prescribed Christoffel maps in the chart at each point are built, such as the
Levi-Civita connection of a strong nondegenerate metric.

Neither completeness nor finite dimensionality is assumed, and the model may have boundary or
corners: all derivatives are taken within $`\operatorname{range}(I)`, as in
{name}`VectorField.mlieBracketWithin`.

## Main definitions and results

* {forward}`TauCeti.Manifold.chartCovariantDerivative`: the derivative of the chart representative
  of a vector field in the chart at the base point.
* {forward}`TauCeti.Manifold.chartCovariantDerivative_apply`: its defining formula.
* {forward}`TauCeti.Manifold.isTorsionFree_chartCovariantDerivative`: the derivative is torsion
  free.
-/

public section

open Bundle Set VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I 1 M]

variable (I M) in
/-- *The covariant derivative in the chart at the base point.* At each point $`x`, $`\nabla Y x` is
the derivative within {lean}`range I`, at the chart image of $`x`, of the representative of $`Y` in
the extended chart at $`x`. It is a covariant derivative on the tangent bundle of any manifold
modelled on a normed space, and it is torsion free; it need not depend continuously on the base
point. -/
def chartCovariantDerivative : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) where
  toFun Y x := (fderivWithin 𝕜
    (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm Y (range I) : E → E)
    (range I) (extChartAt I x x) : E →L[𝕜] E)
  isCovariantDerivativeOnUniv := {
    add := by
      intro σ σ' x hσ hσ' _
      rw [mpullbackWithin_add]
      exact fderivWithin_add I.uniqueDiffWithinAt_image
        hσ.differentiableWithinAt_mpullbackWithin_extChartAt_symm
        hσ'.differentiableWithinAt_mpullbackWithin_extChartAt_symm
    leibniz := by
      intro σ f x hσ hf _
      have hc : DifferentiableWithinAt 𝕜 (f ∘ (extChartAt I x).symm) (range I)
          (extChartAt I x x) := by
        simpa [writtenInExtChartAt, extChartAt_model_space_eq_id] using
          hf.differentiableWithinAt_writtenInExtChartAt
      have hV : DifferentiableWithinAt 𝕜
          (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm σ (range I)) (range I)
          (extChartAt I x x) :=
        hσ.differentiableWithinAt_mpullbackWithin_extChartAt_symm
      have hfun : (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (f • σ) (range I) : E → E) =
          fun z ↦ f ((extChartAt I x).symm z) •
            (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm σ (range I) z : E) :=
        funext fun z ↦ mpullbackWithin_smul_apply
      rw [hfun]
      refine ((hc.hasFDerivWithinAt.smul hV.hasFDerivWithinAt).fderivWithin
        I.uniqueDiffWithinAt_image).trans ?_
      simp only [Function.comp_apply, extChartAt_to_inv, mpullbackWithin_extChartAt_symm_self]
      congr 2
      ext v
      simp only [mvfderiv, hf.mfderiv, writtenInExtChartAt, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, Function.id_comp]
      -- `NormedSpace.fromTangentSpace` and `tangentSpaceCastModel` are Mathlib's definitional
      -- identifications of tangent spaces with the model space; their underlying maps are the
      -- identity, so both sides are the same derivative of `f` read in the chart.
      rfl }

/-- The covariant derivative in the chart at the base point differentiates the chart
representative of the field. -/
theorem chartCovariantDerivative_apply (Y : Π x : M, TangentSpace I x) (x : M) :
    chartCovariantDerivative I M Y x =
      (fderivWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm Y (range I) : E → E)
        (range I) (extChartAt I x x) : E →L[𝕜] E) :=
  (rfl)

/-- *The covariant derivative in the chart at the base point is torsion free*: both
$`\nabla_X Y - \nabla_Y X` and the Lie bracket $`[X, Y]` at {lean}`x` are computed from the
representatives of {lean}`X` and {lean}`Y` in the chart at {lean}`x`. -/
theorem isTorsionFree_chartCovariantDerivative :
    (chartCovariantDerivative I M).IsTorsionFree := by
  refine (CovariantDerivative.isTorsionFree_iff _).2 fun {X Y x} _ _ ↦ ?_
  rw [← mlieBracketWithin_univ, ← lieBracketWithin_mpullbackWithin_extChartAt_symm X Y univ x,
    preimage_univ, univ_inter]
  simp only [lieBracketWithin, chartCovariantDerivative_apply,
    mpullbackWithin_extChartAt_symm_self]
  -- The two sides differ only in that the difference is taken in `TangentSpace I x` on one side
  -- and in the model space `E` on the other, which are definitionally the same normed space.
  rfl

end TauCeti.Manifold
