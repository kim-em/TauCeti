/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Minkowski
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Conformal
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

set_option doc.verso true

/-!
# The conformal connection tensor of the Minkowski metric

For the Minkowski metric $`g = -dt^2 + \langle dx, dx \rangle` on $`\mathbb{R} \times E` and the
function $`u = t`, the sharp of $`dt` for $`g` is $`-\partial_t`, so the conformal connection tensor
of $`u` takes the value
$`A(\partial_x, \partial_x) = -g(\partial_x, \partial_x) g^\sharp(dt) = \partial_t` on a unit vector
$`\partial_x` of $`E`. By the conformal connection formula
{name}`TauCeti.Manifold.ContMDiffNondegenerateMetric.chartLeviCivitaConnection_conformal_apply`, the
Levi-Civita connection of $`e^{2t} g` is
$`\nabla^{\hat g}_{\partial_x} \partial_x = \nabla^g_{\partial_x} \partial_x + \partial_t`. This
pins down the sign of the last term of the tensor: with $`+ g(X, Y) g^\sharp(du)` it would be
$`-\partial_t`. Directly, the Christoffel symbol of $`\hat g = e^{2t}(-dt^2 + dx^2)` is
$`\hat\Gamma^t_{xx} = -\tfrac{1}{2} \hat g^{tt} \partial_t \hat g_{xx} = 1`.
-/

public section

noncomputable section

open TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Examples.ConformalConnection

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- *Check.* For the Minkowski metric $`-dt^2 + \langle dx, dx \rangle` on $`\mathbb{R} \times E`,
the sharp of the differential of the time coordinate $`t` is $`-\partial_t`. -/
theorem inverse_minkowski_mvfderiv_fst (k : ℕ∞ω) (p : ℝ × E) :
    ((minkowskiMetric E k).val p).inverse (mvfderiv 𝓘(ℝ, ℝ × E) Prod.fst p) =
      (NormedSpace.fromTangentSpace p).symm (-1, 0) := by
  refine (((minkowskiMetric E k).val.isStrong.eq_inverse_apply_iff p _ _).2 fun w ↦ ?_).symm
  obtain ⟨z, rfl⟩ := (NormedSpace.fromTangentSpace p).symm.surjective w
  rw [LorentzianMetric.val_apply, minkowskiMetric_apply, mvfderiv_eq_fderiv_apply, fderiv_fst]
  simp [NormedSpace.fromTangentSpace_symm_apply]

/-- *Check.* For the Minkowski metric $`-dt^2 + \langle dx, dx \rangle` on $`\mathbb{R} \times E`
and $`u = t`, the conformal connection tensor takes the value
$`A(\partial_x, \partial_x) = \langle \partial_x, \partial_x \rangle \partial_t` on a spatial vector
$`\partial_x`, read in $`\mathbb{R} \times E` through {name}`NormedSpace.fromTangentSpace`. -/
theorem conformalConnectionTensor_minkowski_fst (k : ℕ∞ω) (p : ℝ × E) (e : E) :
    (minkowskiMetric E k).val.conformalConnectionTensor Prod.fst p
        ((NormedSpace.fromTangentSpace p).symm (0, e))
        ((NormedSpace.fromTangentSpace p).symm (0, e)) =
      (NormedSpace.fromTangentSpace p).symm (⟪e, e⟫_ℝ, 0) := by
  apply (NormedSpace.fromTangentSpace p).injective
  rw [conformalConnectionTensor_apply, inverse_minkowski_mvfderiv_fst,
    LorentzianMetric.val_apply, minkowskiMetric_apply,
    mvfderiv_eq_fderiv_apply, fderiv_fst]
  simp only [map_sub, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  simp [NormedSpace.fromTangentSpace_symm_apply]

end TauCeti.Examples.ConformalConnection
