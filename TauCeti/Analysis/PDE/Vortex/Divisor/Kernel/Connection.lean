/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Metric
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Compact
import TauCeti.Analysis.Calculus.ContDiff.ContinuousLinearMap
import TauCeti.Analysis.Normed.Operator.CompactFamily
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^2` connection of the vortex kernel bundle and its Cauchy–Riemann operator

For $`c \in \mathbb{C}^m`, $`m \ge 1`, let $`y_c` be the normalized plane vortex whose zero divisor
has the symmetric coordinates $`c` ({name}`TauCeti.Vortex.normalizedVortex`), collisions of zeros
included, let $`F_c : \mathbb{C}^m \to L^2(\mathbb{C}; \mathbb{R}^4)`, $`v \mapsto [E_c^{-1} v]`, be
its kernel frame ({name}`TauCeti.Vortex.normalizedVortexKernelFrame`), and let $`\kappa_c` be the
orthogonal left inverse of $`F_c`, so that $`F_c \circ \kappa_c` is the $`L^2`-orthogonal projection
$`\Pi_c` onto the weak kernel $`K_c` of the gauge-fixed operator at $`y_c`. The kernels $`K_c` form
a vector bundle over the divisor space, and $`F` is a smooth frame of it. In Taubes's construction
of Seiberg–Witten solutions near a pseudoholomorphic curve the divisor moves with the base point
$`w` of the curve, $`c = \sigma w`, the slow variables are sections
$`w \mapsto F_{\sigma w} (\gamma w)` of the pulled-back kernel bundle, and the slow equations are
the kernel components of the paired row of the normal model. This file computes those kernel
components in the frame $`F`.

*The connection form.* The orthogonal projection of the derivative of the frame back onto the
kernel defines the _$`L^2` connection_ of the kernel bundle, with connection form

$`A_c(a) v = \kappa_c((\partial_a F)_c v)`

in the frame $`F` ({forward}`TauCeti.Vortex.normalizedVortexKernelConnectionForm`). It is smooth in
$`c` ({forward}`TauCeti.Vortex.contDiff_normalizedVortexKernelConnectionForm`) and uniformly bounded
over compact windows of divisors
({forward}`TauCeti.Vortex.exists_norm_normalizedVortexKernelConnectionForm_apply_le`). It is
compatible with the two structures of the kernel bundle:

* the $`L^2` metric $`g_c(v, w) = \langle F_c v, F_c w \rangle`
  ({name}`TauCeti.Vortex.normalizedVortexKernelMetric`):
  $`\partial_a g_c(v, w) = g_c(A_c(a) v, w) + g_c(v, A_c(a) w)`
  ({forward}`TauCeti.Vortex.fderiv_normalizedVortexKernelMetric_apply`), because $`F_c w` lies in
  the kernel, so
  $`\langle (\partial_a F)_c v, F_c w \rangle = \langle \Pi_c (\partial_a F)_c v, F_c w \rangle`;
* the complex structure: the complex structure $`J` of variations, acting on $`L^2` fields
  pointwise, preserves the kernels and is multiplication by $`i` in divisor coordinates,
  $`J(F_c v) = F_c(i v)` ({name}`TauCeti.Vortex.compLpL_normalizedVortexKernelFrame_apply`). It
  commutes with the projections $`\Pi_c`, so $`\kappa_c(J u) = i \kappa_c u`
  ({name}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_compLpL_apply`), and the
  connection form is complex linear: $`A_c(a) (i v) = i A_c(a) v`
  ({forward}`TauCeti.Vortex.normalizedVortexKernelConnectionForm_apply_I_smul`).

So the $`L^2` connection is a Hermitian connection on the complex kernel bundle over the divisor
space, read in the frame of divisor coordinates.

*Covariant derivatives.* Along a family $`\sigma` of divisor coordinates and a family $`\gamma` of
kernel coordinates, the kernel component of the derivative of the kernel fields
$`F_{\sigma x} (\gamma x)` is the covariant derivative of $`\gamma`:

$`\kappa_{\sigma x}(\partial_d(F_\sigma \gamma)) = \partial_d \gamma + A_{\sigma x}(\partial_d \sigma) \gamma`

({forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply`), the
derivative of $`F_{\sigma} \gamma` being
$`F_\sigma(\partial_d \gamma) + (\partial_{\partial_d \sigma} F) \gamma`
({name}`HasFDerivAt.normalizedVortexKernelFrame_apply`).

*The Cauchy–Riemann operator.* Over the base $`w = s + i t`, the base coupling of the paired row of
the normal model on an $`L^2` family $`\Xi` is $`\partial_s \Xi + J \partial_t \Xi`. On the
kernel-valued family $`\Xi w = F_{\sigma w} (\gamma w)` its kernel component, in divisor
coordinates, is

$`\kappa_{\sigma w}(\partial_s \Xi + J \partial_t \Xi) = (\nabla_s \gamma + i \nabla_t \gamma)`,
$`\nabla_d \gamma = \partial_d \gamma + A_{\sigma w}(\partial_d \sigma) \gamma`

({forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv`):
twice the Cauchy–Riemann operator $`\bar\partial^A` of the kernel bundle pulled back by $`\sigma`.
For a constant divisor the connection terms vanish and this is
$`2 \partial\operatorname{bar}(\gamma)`, the slow block of the frozen model
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.NormalModel.SlowFamily")}`TauCeti.SeibergWitten.pairedBaseCoupling_fderiv_gaugeFixedKernelEquivCoeff_symm`).
The motion of the divisor contributes the zeroth-order term
$`A(\partial_s \sigma) \gamma + i A(\partial_t \sigma) \gamma`, which over a compact window of
divisors is at most a constant times $`(|\partial_s \sigma| + |\partial_t \sigma|) |\gamma|`
({forward}`TauCeti.Vortex.exists_norm_orthogonalLeftInverse_fderiv_add_compLpL_fderiv_sub_le`). In
Taubes's rescaled coordinates $`\partial\sigma = O(h)`, so it is a perturbation of order $`h` of
$`2 \bar\partial`.

*Arbitrary families.* A family $`u` of $`L^2` fields along the moving divisor need not take values
in the kernels; its slow coordinates are $`\gamma y = \kappa_{\sigma y} (u y)`, the divisor
coordinates of $`\Pi_{\sigma y} (u y)`. Differentiating $`\kappa_c(F_c v) = v` gives
$`(\partial_a \kappa)_c (F_c v) = -A_c(a) v`
({forward}`TauCeti.Vortex.fderiv_orthogonalLeftInverse_apply_normalizedVortexKernelFrame`), so the
derivative of $`\kappa_{\sigma}` only sees the fast part $`u - \Pi_{\sigma} u` beyond the connection
term:

$`\kappa_{\sigma x}(\partial_d u) = \nabla_d \gamma - (\partial_{\partial_d \sigma} \kappa)_{\sigma x}(u x - \Pi_{\sigma x}(u x))`

({forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_eq_add_sub`).
Hence the kernel coordinates of $`\partial_s u + J \partial_t u` are
$`\nabla_s \gamma + i \nabla_t \gamma` up to a term bounded over a compact window by a constant
times $`(|\partial_s \sigma| + |\partial_t \sigma|) \|u - \Pi_\sigma u\|`
({forward}`TauCeti.Vortex.exists_norm_orthogonalLeftInverse_fderiv_add_compLpL_fderiv_sub_le_mul_norm_sub`):
the motion of the divisor couples the slow equation to the fast part only at order
$`|\partial\sigma|`.

## Main definitions

* {forward}`TauCeti.Vortex.normalizedVortexKernelConnectionForm`: the connection form $`A_c` of the
  $`L^2` connection of the kernel bundle in the frame of divisor coordinates.

## Main results

* {forward}`TauCeti.Vortex.fderiv_normalizedVortexKernelMetric_apply`: the connection is metric.
* {forward}`TauCeti.Vortex.normalizedVortexKernelConnectionForm_apply_I_smul`: the connection is
  complex linear.
* {forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply`: kernel
  components of derivatives of kernel fields are covariant derivatives.
* {forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv`:
  the kernel component of $`\partial_s \Xi + J \partial_t \Xi` on a kernel-valued family is
  $`\nabla_s \gamma + i \nabla_t \gamma`.
* {forward}`TauCeti.Vortex.exists_norm_orthogonalLeftInverse_fderiv_add_compLpL_fderiv_sub_le`:
  it differs from $`\partial_s \gamma + i \partial_t \gamma` by at most a window constant times
  $`(|\partial_s \sigma| + |\partial_t \sigma|) |\gamma|`.
* TauCeti.Vortex.
  {forward (full := TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv_eq_add_sub)}`orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv_eq_add_sub`:
  for an arbitrary family $`u` of $`L^2` fields with slow coordinates $`\gamma = \kappa_{\sigma} u`,
  the kernel coordinates of $`\partial_s u + J \partial_t u` are
  $`\nabla_s \gamma + i \nabla_t \gamma` minus the derivative of $`\kappa_{\sigma}` applied to the
  fast part $`u - \Pi_{\sigma} u`.
* {forward}`TauCeti.Vortex.exists_norm_orthogonalLeftInverse_fderiv_add_compLpL_fderiv_sub_le_mul_norm_sub`:
  that correction is at most a window constant times
  $`(|\partial_s \sigma| + |\partial_t \sigma|) \|u - \Pi_\sigma u\|`.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
* T. M. Samols, _Vortex scattering_, Comm. Math. Phys. 145 (1992), 149–179 (the $`L^2` metric on
  the moduli space of vortices).
-/

public section

noncomputable section

open MeasureTheory Module Complex
open scoped RealInnerProductSpace ContDiff

namespace TauCeti.Vortex

local notation "L²ℝ⁴" => Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)

/-- The complex structure `J` of variations as a bounded operator on `ℝ⁴`. -/
local notation "Jℝ⁴" =>
  (variationComplexStructure : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

variable {m : ℕ} (hm : 0 < m)

/-! ### The connection form -/

section ConnectionForm

/-- *The $`L^2` connection form of the vortex kernel bundle.* In the frame
$`F_c : v \mapsto [E_c^{-1} v]` of the kernels of the gauge-fixed operators at the normalized
vortices $`y_c` ({name}`TauCeti.Vortex.normalizedVortexKernelFrame`), the $`L^2` connection, the
orthogonal projection of the derivative onto the kernel, has connection form
$`A_c(a) v = \kappa_c((\partial_a F)_c v)`, where $`\kappa_c` is the orthogonal left inverse of
$`F_c`, reading the kernel component in divisor coordinates. -/
def normalizedVortexKernelConnectionForm (c : Fin m → ℂ) :
    (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  (ContinuousLinearMap.compL ℝ (Fin m → ℂ) L²ℝ⁴ (Fin m → ℂ)
    (normalizedVortexKernelFrame hm c).orthogonalLeftInverse).comp
    (fderiv ℝ (normalizedVortexKernelFrame hm) c)

@[simp]
theorem normalizedVortexKernelConnectionForm_apply (c a v : Fin m → ℂ) :
    normalizedVortexKernelConnectionForm hm c a v =
      (normalizedVortexKernelFrame hm c).orthogonalLeftInverse
        (fderiv ℝ (normalizedVortexKernelFrame hm) c a v) :=
  (rfl)

/-- *The connection form is smooth in the divisor*, in operator norm, collisions of zeros
included. -/
theorem contDiff_normalizedVortexKernelConnectionForm :
    ContDiff ℝ ∞ (normalizedVortexKernelConnectionForm hm) := by
  have hF : ContDiff ℝ ∞ (fderiv ℝ (normalizedVortexKernelFrame hm)) :=
    (contDiff_normalizedVortexKernelFrame hm).fderiv_right (m := ∞) (by simp)
  -- The divisor coordinates are finite-dimensional, so smoothness is checked on each `A_c(a) v`.
  refine contDiff_clm_apply_iff.2 fun a ↦ contDiff_clm_apply_iff.2 fun v ↦ ?_
  simp only [normalizedVortexKernelConnectionForm_apply]
  exact (contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame hm).clm_apply
    ((hF.clm_apply contDiff_const).clm_apply contDiff_const)

/-- *The connection form is uniformly bounded over a compact window of divisors.* For a compact set
{lean}`S` of divisor coordinates there is $`C \ge 0` with $`|A_c(a) v| \le C |a| |v|` for every
$`c \in S`. -/
theorem exists_norm_normalizedVortexKernelConnectionForm_apply_le {S : Set (Fin m → ℂ)}
    (hS : IsCompact S) :
    ∃ C, 0 ≤ C ∧ ∀ c ∈ S, ∀ a v,
      ‖normalizedVortexKernelConnectionForm hm c a v‖ ≤ C * ‖a‖ * ‖v‖ := by
  obtain ⟨C, hC, h⟩ := hS.exists_forall_norm_apply_le_mul_norm
    (contDiff_normalizedVortexKernelConnectionForm hm).continuous.continuousOn
  exact ⟨C, hC, fun c hc a v ↦ ((normalizedVortexKernelConnectionForm hm c a).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h c hc a) (norm_nonneg v))⟩

/-- The derivative of a kernel field $`c \mapsto F_c v` with fixed divisor coordinates {lean}`v`. -/
private theorem hasFDerivAt_normalizedVortexKernelFrame_apply (c v : Fin m → ℂ) :
    HasFDerivAt (fun c' ↦ normalizedVortexKernelFrame hm c' v)
      ((fderiv ℝ (normalizedVortexKernelFrame hm) c).flip v) c := by
  simpa using (hasFDerivAt_id c).normalizedVortexKernelFrame_apply hm (hasFDerivAt_const v c)

/-- The derivative of the kernel frame intertwines the complex structure of variations with
multiplication by $`i`, as the frame does. -/
private theorem fderiv_normalizedVortexKernelFrame_apply_I_smul (c a v : Fin m → ℂ) :
    fderiv ℝ (normalizedVortexKernelFrame hm) c a (I • v) =
      (Jℝ⁴).compLpL 2 volume (fderiv ℝ (normalizedVortexKernelFrame hm) c a v) := by
  have h₁ := hasFDerivAt_normalizedVortexKernelFrame_apply hm c (I • v)
  have h₂ := ((Jℝ⁴).compLpL 2 volume).hasFDerivAt.comp c
    (hasFDerivAt_normalizedVortexKernelFrame_apply hm c v)
  simp_rw [Function.comp_def, compLpL_normalizedVortexKernelFrame_apply] at h₂
  exact congr($(h₁.unique h₂) a)

/-- *The connection form is complex linear*: $`A_c(a) (i v) = i A_c(a) v`. The $`L^2` connection
of the kernel bundle preserves its complex structure. -/
theorem normalizedVortexKernelConnectionForm_apply_I_smul (c a v : Fin m → ℂ) :
    normalizedVortexKernelConnectionForm hm c a (I • v) =
      I • normalizedVortexKernelConnectionForm hm c a v := by
  rw [normalizedVortexKernelConnectionForm_apply, fderiv_normalizedVortexKernelFrame_apply_I_smul,
    orthogonalLeftInverse_normalizedVortexKernelFrame_compLpL_apply,
    normalizedVortexKernelConnectionForm_apply]

/-- The derivative of the frame, paired with a kernel field, only sees its kernel component:
$`\langle (\partial_a F)_c v, F_c w \rangle = \langle F_c (A_c(a) v), F_c w \rangle`. -/
private theorem inner_fderiv_normalizedVortexKernelFrame_apply (c a v w : Fin m → ℂ) :
    ⟪fderiv ℝ (normalizedVortexKernelFrame hm) c a v, normalizedVortexKernelFrame hm c w⟫ =
      ⟪normalizedVortexKernelFrame hm c (normalizedVortexKernelConnectionForm hm c a v),
        normalizedVortexKernelFrame hm c w⟫ := by
  have hw : normalizedVortexKernelFrame hm c w ∈ weakGaugeFixedKernel (normalizedVortex c) := by
    rw [← range_normalizedVortexKernelFrame hm c]
    exact ⟨w, rfl⟩
  rw [normalizedVortexKernelConnectionForm_apply,
    normalizedVortexKernelFrame_orthogonalLeftInverse_apply,
    Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hw]

/-- *The connection is metric.* The derivative of the $`L^2` metric $`g_c` of the kernel bundle in
a direction {lean}`a` of the divisor coordinates is
$`\partial_a g_c(v, w) = g_c(A_c(a) v, w) + g_c(v, A_c(a) w)`. -/
theorem fderiv_normalizedVortexKernelMetric_apply (c a v w : Fin m → ℂ) :
    fderiv ℝ (fun c' ↦ normalizedVortexKernelMetric hm c' v w) c a =
      normalizedVortexKernelMetric hm c (normalizedVortexKernelConnectionForm hm c a v) w +
        normalizedVortexKernelMetric hm c v (normalizedVortexKernelConnectionForm hm c a w) := by
  simp_rw [normalizedVortexKernelMetric_apply]
  rw [((hasFDerivAt_normalizedVortexKernelFrame_apply hm c v).inner ℝ
    (hasFDerivAt_normalizedVortexKernelFrame_apply hm c w)).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.flip_apply]
  rw [inner_fderiv_normalizedVortexKernelFrame_apply,
    real_inner_comm (fderiv ℝ (normalizedVortexKernelFrame hm) c a w),
    inner_fderiv_normalizedVortexKernelFrame_apply,
    real_inner_comm _ (normalizedVortexKernelFrame hm c v),
    add_comm]

end ConnectionForm

/-! ### Covariant derivatives and the Cauchy–Riemann operator -/

section Covariant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- *The kernel component of the derivative of a kernel field is its covariant derivative.* Let
{lean}`σ` be a family of divisor coordinates and {lean}`γ` a family of kernel coordinates,
differentiable at {lean}`x`. The kernel coordinates at $`y_{\sigma x}` of the derivative in a
direction {lean}`d` of the kernel fields $`F_{\sigma y} (\gamma y)` are
$`\partial_d \gamma + A_{\sigma x}(\partial_d \sigma) \gamma`.
-/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply {σ γ : X → Fin m → ℂ}
    {x : X} (hσ : DifferentiableAt ℝ σ x) (hγ : DifferentiableAt ℝ γ x) (d : X) :
    (normalizedVortexKernelFrame hm (σ x)).orthogonalLeftInverse
        (fderiv ℝ (fun y ↦ normalizedVortexKernelFrame hm (σ y) (γ y)) x d) =
      fderiv ℝ γ x d + normalizedVortexKernelConnectionForm hm (σ x) (fderiv ℝ σ x d) (γ x) := by
  rw [(hσ.hasFDerivAt.normalizedVortexKernelFrame_apply hm hγ.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, map_add,
    orthogonalLeftInverse_normalizedVortexKernelFrame_apply,
    normalizedVortexKernelConnectionForm_apply]

/-- *The projection of the derivative of a kernel field onto the kernel.* In the setting of
{name}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply`, the
$`L^2`-orthogonal projection onto the weak kernel at $`y_{\sigma x}` of the derivative of
$`F_{\sigma y} (\gamma y)` in a direction {lean}`d` is the kernel field
$`F_{\sigma x}(\partial_d \gamma + A_{\sigma x}(\partial_d \sigma) \gamma)`. -/
theorem starProjection_weakGaugeFixedKernel_fderiv_normalizedVortexKernelFrame_apply
    {σ γ : X → Fin m → ℂ} {x : X} (hσ : DifferentiableAt ℝ σ x) (hγ : DifferentiableAt ℝ γ x)
    (d : X) :
    (weakGaugeFixedKernel (normalizedVortex (σ x))).starProjection
        (fderiv ℝ (fun y ↦ normalizedVortexKernelFrame hm (σ y) (γ y)) x d) =
      normalizedVortexKernelFrame hm (σ x)
        (fderiv ℝ γ x d +
          normalizedVortexKernelConnectionForm hm (σ x) (fderiv ℝ σ x d) (γ x)) := by
  rw [← normalizedVortexKernelFrame_orthogonalLeftInverse_apply,
    orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply hm hσ hγ]

variable {σ γ : ℂ → Fin m → ℂ} {w : ℂ}

/-- *The kernel component of the paired base coupling on a kernel-valued family.* Let
$`\sigma, \gamma : \mathbb{C} \to \mathbb{C}^m` be a family of divisor coordinates and a family of
kernel coordinates over the base $`w = s + i t`, real differentiable at {lean}`w`, and
$`\Xi w' = F_{\sigma w'} (\gamma w')` the kernel-valued family of $`L^2` fields. The kernel
coordinates at $`y_{\sigma w}` of $`\partial_s \Xi + J \partial_t \Xi`, with $`J` the complex
structure of variations acting pointwise, are $`\nabla_s \gamma + i \nabla_t \gamma`, for the
covariant derivative $`\nabla_d \gamma = \partial_d \gamma + A_{\sigma w}(\partial_d \sigma) \gamma`
of the $`L^2` connection: twice the Cauchy–Riemann operator of the kernel bundle pulled back by
{lean}`σ`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv
    (hσ : DifferentiableAt ℝ σ w) (hγ : DifferentiableAt ℝ γ w) :
    (normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse
        (fderiv ℝ (fun w' ↦ normalizedVortexKernelFrame hm (σ w') (γ w')) w 1 +
          (Jℝ⁴).compLpL 2 volume
            (fderiv ℝ (fun w' ↦ normalizedVortexKernelFrame hm (σ w') (γ w')) w I)) =
      (fderiv ℝ γ w 1 + normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w 1) (γ w)) +
        I • (fderiv ℝ γ w I +
          normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w I) (γ w)) := by
  rw [map_add, orthogonalLeftInverse_normalizedVortexKernelFrame_compLpL_apply hm,
    orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply hm hσ hγ,
    orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply hm hσ hγ]

/-- *The kernel component of the paired base coupling vanishes exactly on solutions of the
Cauchy–Riemann equation of the kernel bundle.* In the setting of
{name}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv`,
$`\partial_s \Xi + J \partial_t \Xi` is $`L^2`-orthogonal to the weak kernel at $`y_{\sigma w}`
exactly when $`\nabla_s \gamma + i \nabla_t \gamma = 0` at {lean}`w`. -/
theorem fderiv_add_compLpL_fderiv_mem_orthogonal_weakGaugeFixedKernel_iff
    (hσ : DifferentiableAt ℝ σ w) (hγ : DifferentiableAt ℝ γ w) :
    fderiv ℝ (fun w' ↦ normalizedVortexKernelFrame hm (σ w') (γ w')) w 1 +
        (Jℝ⁴).compLpL 2 volume
          (fderiv ℝ (fun w' ↦ normalizedVortexKernelFrame hm (σ w') (γ w')) w I) ∈
        (weakGaugeFixedKernel (normalizedVortex (σ w)))ᗮ ↔
      (fderiv ℝ γ w 1 + normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w 1) (γ w)) +
        I • (fderiv ℝ γ w I +
          normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w I) (γ w)) = 0 := by
  rw [← orthogonalLeftInverse_normalizedVortexKernelFrame_eq_zero_iff hm,
    orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv hm hσ hγ]

/-- *The motion of the divisor perturbs the Cauchy–Riemann operator by a bounded zeroth-order term.*
Over a compact window {lean}`S` of divisor coordinates there is $`C \ge 0` such that, in the setting
of
{name}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv`
with $`\sigma w \in S`, the kernel coordinates of $`\partial_s \Xi + J \partial_t \Xi` differ from
$`\partial_s \gamma + i \partial_t \gamma`, those of the frozen model, by at most
$`C (|\partial_s \sigma| + |\partial_t \sigma|) |\gamma w|`. -/
theorem exists_norm_orthogonalLeftInverse_fderiv_add_compLpL_fderiv_sub_le
    {S : Set (Fin m → ℂ)} (hS : IsCompact S) :
    ∃ C, 0 ≤ C ∧ ∀ (σ γ : ℂ → Fin m → ℂ) (w : ℂ), σ w ∈ S → DifferentiableAt ℝ σ w →
      DifferentiableAt ℝ γ w →
      ‖(normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse
          (fderiv ℝ (fun w' ↦ normalizedVortexKernelFrame hm (σ w') (γ w')) w 1 +
            (Jℝ⁴).compLpL 2 volume
              (fderiv ℝ (fun w' ↦ normalizedVortexKernelFrame hm (σ w') (γ w')) w I)) -
          (fderiv ℝ γ w 1 + I • fderiv ℝ γ w I)‖ ≤
        C * (‖fderiv ℝ σ w 1‖ + ‖fderiv ℝ σ w I‖) * ‖γ w‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_normalizedVortexKernelConnectionForm_apply_le hm hS
  refine ⟨C, hC, fun σ γ w hw hσ hγ ↦ ?_⟩
  rw [orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv hm hσ hγ,
    smul_add, show ∀ a b c d : Fin m → ℂ, a + b + (c + d) - (a + c) = b + d from
      fun _ _ _ _ ↦ by abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_I, one_mul, mul_add, add_mul]
  exact add_le_add (h _ hw _ _) (h _ hw _ _)

end Covariant

/-! ### The kernel component of the derivative of an arbitrary family -/

section Arbitrary

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- *The derivative of the kernel coordinates on a kernel field is minus the connection form.*
Differentiating $`\kappa_c(F_c v) = v` in a direction {lean}`a` of the divisor coordinates gives
$`(\partial_a \kappa)_c (F_c v) = -A_c(a) v`. -/
theorem fderiv_orthogonalLeftInverse_apply_normalizedVortexKernelFrame (c a v : Fin m → ℂ) :
    fderiv ℝ (fun c' ↦ (normalizedVortexKernelFrame hm c').orthogonalLeftInverse) c a
        (normalizedVortexKernelFrame hm c v) =
      -normalizedVortexKernelConnectionForm hm c a v :=
  ((contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame hm).differentiable (by simp)
    c).hasFDerivAt.apply_apply_eq_neg_of_eventually_comp_eq_id
    (((contDiff_normalizedVortexKernelFrame hm).differentiable (by simp) c).hasFDerivAt)
    (.of_forall fun c' ↦ ContinuousLinearMap.orthogonalLeftInverse_comp_self
      (hasLeftInverse_normalizedVortexKernelFrame hm c')) a v

/-- *The kernel component of the derivative of an arbitrary family of $`L^2` fields.* Let {lean}`σ`
be a family of divisor coordinates and {lean}`u` a family of $`L^2` fields, differentiable at
{lean}`x`, with slow coordinates $`\gamma y = \kappa_{\sigma y} (u y)`. The kernel coordinates at
$`y_{\sigma x}` of the derivative of {lean}`u` in a direction {lean}`d` are the covariant derivative
$`\partial_d \gamma + A_{\sigma x}(\partial_d \sigma) \gamma` minus the derivative of the kernel
coordinates $`\kappa` in the direction $`\partial_d \sigma`, applied to the fast part
$`u x - \Pi_{\sigma x} (u x)`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_eq_add_sub {σ : X → Fin m → ℂ}
    {u : X → L²ℝ⁴} {x : X} (hσ : DifferentiableAt ℝ σ x) (hu : DifferentiableAt ℝ u x) (d : X) :
    (normalizedVortexKernelFrame hm (σ x)).orthogonalLeftInverse (fderiv ℝ u x d) =
      fderiv ℝ (fun y ↦ (normalizedVortexKernelFrame hm (σ y)).orthogonalLeftInverse (u y)) x d +
        normalizedVortexKernelConnectionForm hm (σ x) (fderiv ℝ σ x d)
          ((normalizedVortexKernelFrame hm (σ x)).orthogonalLeftInverse (u x)) -
        fderiv ℝ (fun c ↦ (normalizedVortexKernelFrame hm c).orthogonalLeftInverse) (σ x)
          (fderiv ℝ σ x d)
          (u x - (weakGaugeFixedKernel (normalizedVortex (σ x))).starProjection (u x)) := by
  have hκ := ((contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame hm).differentiable
    (by simp) (σ x)).hasFDerivAt
  have h : HasFDerivAt
      (fun y ↦ (normalizedVortexKernelFrame hm (σ y)).orthogonalLeftInverse (u y)) _ x :=
    (hκ.comp x hσ.hasFDerivAt).clm_apply hu.hasFDerivAt
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply]
  -- The kernel part of `u x` is `F_{σ x} (κ_{σ x} (u x))`, on which `∂κ` is `-A`.
  rw [← normalizedVortexKernelFrame_orthogonalLeftInverse_apply hm, map_sub,
    fderiv_orthogonalLeftInverse_apply_normalizedVortexKernelFrame]
  abel

variable {σ : ℂ → Fin m → ℂ} {u : ℂ → L²ℝ⁴} {w : ℂ}

/-- *The kernel component of the paired base coupling on an arbitrary family.* Let
$`\sigma : \mathbb{C} \to \mathbb{C}^m` be a family of divisor coordinates and {lean}`u` a family of
$`L^2` fields over the base $`w = s + i t`, real differentiable at {lean}`w`, with slow coordinates
$`\gamma w' = \kappa_{\sigma w'} (u w')`. The kernel coordinates at $`y_{\sigma w}` of
$`\partial_s u + J \partial_t u` are $`\nabla_s \gamma + i \nabla_t \gamma`, for the covariant
derivative $`\nabla_d \gamma = \partial_d \gamma + A_{\sigma w}(\partial_d \sigma) \gamma` of the
$`L^2` connection, minus
$`(\partial_{\partial_s \sigma} \kappa + i \partial_{\partial_t \sigma} \kappa)` applied to the fast
part $`u w - \Pi_{\sigma w} (u w)`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv_eq_add_sub
    (hσ : DifferentiableAt ℝ σ w) (hu : DifferentiableAt ℝ u w) :
    (normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse
        (fderiv ℝ u w 1 + (Jℝ⁴).compLpL 2 volume (fderiv ℝ u w I)) =
      (fderiv ℝ (fun w' ↦
            (normalizedVortexKernelFrame hm (σ w')).orthogonalLeftInverse (u w')) w 1 +
          normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w 1)
            ((normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse (u w))) +
        I • (fderiv ℝ (fun w' ↦
              (normalizedVortexKernelFrame hm (σ w')).orthogonalLeftInverse (u w')) w I +
          normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w I)
            ((normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse (u w))) -
        (fderiv ℝ (fun c ↦ (normalizedVortexKernelFrame hm c).orthogonalLeftInverse) (σ w)
            (fderiv ℝ σ w 1)
            (u w - (weakGaugeFixedKernel (normalizedVortex (σ w))).starProjection (u w)) +
          I • fderiv ℝ (fun c ↦ (normalizedVortexKernelFrame hm c).orthogonalLeftInverse) (σ w)
            (fderiv ℝ σ w I)
            (u w - (weakGaugeFixedKernel (normalizedVortex (σ w))).starProjection (u w))) := by
  rw [map_add, orthogonalLeftInverse_normalizedVortexKernelFrame_compLpL_apply hm,
    orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_eq_add_sub hm hσ hu,
    orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_eq_add_sub hm hσ hu, smul_sub]
  abel

/-- *The motion of the divisor couples the slow equation to the fast part at the order of its
velocity.* Over a compact window {lean}`S` of divisor coordinates there is $`C \ge 0` such that, in
the setting of TauCeti.Vortex.
{name}`orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv_eq_add_sub` with
$`\sigma w \in S`, the kernel coordinates of $`\partial_s u + J \partial_t u` differ from
$`\nabla_s \gamma + i \nabla_t \gamma` by at most
$`C (|\partial_s \sigma| + |\partial_t \sigma|) \|u w - \Pi_{\sigma w}(u w)\|`. -/
theorem exists_norm_orthogonalLeftInverse_fderiv_add_compLpL_fderiv_sub_le_mul_norm_sub
    {S : Set (Fin m → ℂ)} (hS : IsCompact S) :
    ∃ C, 0 ≤ C ∧ ∀ (σ : ℂ → Fin m → ℂ) (u : ℂ → L²ℝ⁴) (w : ℂ), σ w ∈ S →
      DifferentiableAt ℝ σ w → DifferentiableAt ℝ u w →
      ‖(normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse
          (fderiv ℝ u w 1 + (Jℝ⁴).compLpL 2 volume (fderiv ℝ u w I)) -
          ((fderiv ℝ (fun w' ↦
                (normalizedVortexKernelFrame hm (σ w')).orthogonalLeftInverse (u w')) w 1 +
              normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w 1)
                ((normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse (u w))) +
            I • (fderiv ℝ (fun w' ↦
                (normalizedVortexKernelFrame hm (σ w')).orthogonalLeftInverse (u w')) w I +
              normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w I)
                ((normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse (u w))))‖ ≤
        C * (‖fderiv ℝ σ w 1‖ + ‖fderiv ℝ σ w I‖) *
          ‖u w - (weakGaugeFixedKernel (normalizedVortex (σ w))).starProjection (u w)‖ := by
  obtain ⟨C, hC⟩ := hS.exists_norm_fderiv_le (f := fun c ↦
    (normalizedVortexKernelFrame hm c).orthogonalLeftInverse) (n := ∞) (by simp) fun c _ ↦
    (contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame hm).contDiffAt
  refine ⟨C, C.coe_nonneg, fun σ u w hw hσ hu ↦ ?_⟩
  set D := fderiv ℝ (fun c ↦ (normalizedVortexKernelFrame hm c).orthogonalLeftInverse) (σ w)
  set f := u w - (weakGaugeFixedKernel (normalizedVortex (σ w))).starProjection (u w)
  have hb (a : Fin m → ℂ) : ‖D a f‖ ≤ C * ‖a‖ * ‖f‖ :=
    (D.le_opNorm₂ a f).trans (by gcongr; exact hC _ hw)
  rw [orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv_eq_add_sub hm hσ
    hu, sub_sub_cancel_left, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_I, one_mul, mul_add, add_mul]
  exact add_le_add (hb _) (hb _)

end Arbitrary

end TauCeti.Vortex
