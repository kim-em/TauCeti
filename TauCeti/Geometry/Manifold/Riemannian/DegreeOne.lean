/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import scripts.DocRoles

set_option doc.verso true

/-!
# Metric duality of smooth one-forms on Riemannian manifolds

On a Riemannian manifold $`(M, g)`, a smooth real one-form $`a`, an element of
{name}`TauCeti.SmoothForm` of degree $`1` with values in $`\mathbb{R}` for $`I` and $`M` defines at
each point $`x : M` a continuous $`\mathbb{R}`-linear functional
$`\operatorname{degreeOneEquiv}(a, x) : T_x M \to \mathbb{R}` whose Riesz-dual tangent vector is
{name}`Riemannian.Tensor.rieszDual` at $`x` of {name}`TauCeti.SmoothForm.degreeOneEquiv` applied to
$`a` and $`x`. This file bridges that musical identification with
{name}`TauCeti.alternatingFormEquiv` in degree $`1`.

## Main results

* {forward}`TauCeti.SmoothForm.alternatingFormEquiv_rieszDual_degreeOneEquiv`: under
  {name}`TauCeti.alternatingFormEquiv`, the $`1`-vector
  $`\operatorname{\iota Multi}(\mathbb{R}, 1, ![(a_x)^\sharp])` maps to
  the value $`a(x)` at $`x` of the underlying section of $`a`.
* {forward}`TauCeti.SmoothForm.alternatingFormInner_eq_inner_rieszDual`: the pointwise inner product
  of two one-forms is the inner product of their Riesz-dual tangent vectors.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 2.
-/

public section

noncomputable section

open Bundle exteriorPower
open scoped Manifold RealInnerProductSpace

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Under {name}`alternatingFormEquiv`, a smooth one-form at {lean}`x` corresponds to the tangent
vector given by the Riesz dual of {name}`SmoothForm.degreeOneEquiv`. -/
theorem alternatingFormEquiv_rieszDual_degreeOneEquiv (a : SmoothForm I M ℝ 1) (x : M) :
    (letI : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
     alternatingFormEquiv (TangentSpace I x) 1
      (ιMulti ℝ 1 ![Riemannian.Tensor.rieszDual (I := I) x (degreeOneEquiv a x)])) =
      a.val x := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  ext w
  have hw : ![w 0] = w := funext fun i ↦ by fin_cases i; rfl
  rw [alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_one]
  simp only [Matrix.of_apply, Matrix.cons_val_fin_one, Riemannian.Tensor.inner_rieszDual,
    degreeOneEquiv_apply_apply_vec, hw]

/-- The pointwise inner product of two smooth one-forms is the inner product of their Riesz-dual
tangent vectors:
$`\langle a_x, b_x\rangle = \langle\!\langle (a_x)^\sharp, (b_x)^\sharp\rangle\!\rangle`. -/
theorem alternatingFormInner_eq_inner_rieszDual (a b : SmoothForm I M ℝ 1) (x : M) :
    (letI : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
     alternatingFormInner (TangentSpace I x) 1 (a.val x) (b.val x)) =
      ⟪Riemannian.Tensor.rieszDual (I := I) x (degreeOneEquiv a x),
        Riemannian.Tensor.rieszDual (I := I) x (degreeOneEquiv b x)⟫ := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rw [← alternatingFormEquiv_rieszDual_degreeOneEquiv a x,
    ← alternatingFormEquiv_rieszDual_degreeOneEquiv b x,
    alternatingFormInner_alternatingFormEquiv, inner_ιMulti_ιMulti, Matrix.det_fin_one]
  simp

end TauCeti.SmoothForm
