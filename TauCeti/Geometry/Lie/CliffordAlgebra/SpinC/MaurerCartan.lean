/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Determinant
public import TauCeti.Geometry.Lie.MaurerCartan.Circle
import scripts.DocRoles

set_option doc.verso true

/-!
# The Maurer–Cartan form of $`\operatorname{Spin}^c(n)` along the central circle

For a smooth map $`w : M \to U(1)`, the pullback of the left Maurer–Cartan form of
$`\operatorname{Spin}^c(n)` along $`y \mapsto [1, w y]` is the logarithmic derivative
$`w^{-1}\, dw = i \lambda_w` carried into the central direction:

$`\theta(d[1, w](v)) = \zeta_{\lambda_w(v)}`

({forward}`CliffordAlgebra.spinCGroup.leftMaurerCartanForm_apply_mfderiv_ofCircle`), where
$`\lambda_w` is {name}`ContMDiffMap.circleLogDeriv` applied to $`w` and $`\zeta_t` is the central
lift ({name}`CliffordAlgebra.spinCGroup.realCentralLift`), the derivative at $`0` of
$`t \mapsto [1, \exp(t i)]`. It follows from the naturality of the Maurer–Cartan form under the
smooth homomorphism $`z \mapsto [1, z]`
({name}`ContMDiffMonoidMorphism.leftMaurerCartanForm_apply_mfderiv`) and from the Maurer–Cartan form
of the circle ({name}`ContMDiffMap.leftMaurerCartanForm_apply_mfderiv_circle`). This is the
Maurer–Cartan term of the action of circle-valued gauge transformations on $`\operatorname{Spin}^c`
connection forms.

## Main results

* {forward}`CliffordAlgebra.spinCGroup.leftMaurerCartanForm_apply_mfderiv_ofCircle`:
  $`\theta(d[1, w](v)) = \zeta_{\lambda_w(v)}`.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter I, §4 (the canonical one-form of a Lie group).
-/

public section

noncomputable section

open CliffordAlgebra Manifold TauCeti TauCeti.CliffordAlgebra
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace CliffordAlgebra.spinCGroup

variable (n : ℕ) (hQ : realCliffordForm n 0 ≠ 0)
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 2 M]

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

/-- *The Maurer–Cartan form along the central circle.* For a smooth map $`w : M \to U(1)`, the left
Maurer–Cartan form of $`\operatorname{Spin}^c(n)` on the velocity of $`y \mapsto [1, w y]` is the
central lift $`\zeta_{\lambda_w(v)}` of the real logarithmic derivative of {lean}`w`, where
$`w^{-1}\, dw = i \lambda_w`. -/
theorem leftMaurerCartanForm_apply_mfderiv_ofCircle (w : C^∞⟮IM, M; 𝓡 1, Circle⟯) (y : M)
    (v : TangentSpace IM y) :
    (leftMaurerCartanForm IC (spinCGroup (realCliffordForm n 0) hQ)).val (ofCircle _ hQ (w y))
        ![mfderiv IM IC (fun y ↦ ofCircle _ hQ (w y)) y v] =
      realCentralLift n hQ (w.circleLogDeriv.val y ![v]) := by
  let φ : ContMDiffMonoidMorphism (𝓡 1) IC ∞ Circle (spinCGroup (realCliffordForm n 0) hQ) :=
    ⟨ofCircle _ hQ, contMDiff_realOfCircle n hQ⟩
  have hof : MDifferentiable (𝓡 1) IC (ofCircle (realCliffordForm n 0) hQ) :=
    (contMDiff_realOfCircle n hQ).mdifferentiable (by simp)
  have hw : MDifferentiableAt IM (𝓡 1) w y := (w.contMDiff y).mdifferentiableAt (by simp)
  -- `θ (d[1, ·] ξ) = d[1, ·]_1 (θ ξ)`: the naturality of the Maurer–Cartan form under `[1, ·]`.
  have h := φ.leftMaurerCartanForm_apply_mfderiv (w y) (mfderiv IM (𝓡 1) w y v)
  -- `θ (dw v) = d(exp)_0 (λ_w v)` on the circle.
  rw [w.leftMaurerCartanForm_apply_mfderiv_circle y v] at h
  exact (congrArg (fun ξ ↦ (leftMaurerCartanForm IC (spinCGroup (realCliffordForm n 0) hQ)).val
    (ofCircle _ hQ (w y)) ![ξ]) (mfderiv_comp_apply y (hof _) hw v)).trans
    (h.trans ((MonoidHom.groupLieAlgebraMap_apply _ _ _).trans (realCentralLift_apply n hQ _).symm))

end CliffordAlgebra.spinCGroup
