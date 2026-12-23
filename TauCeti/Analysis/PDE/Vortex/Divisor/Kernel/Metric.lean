/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Frame
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Normed.Operator.CompactFamily
import TauCeti.Analysis.PDE.Vortex.Gauge.IntegrationByParts
import TauCeti.MeasureTheory.Function.L2Space
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^2` metric and the kernel coordinates of the plane vortices over the divisor space

For $`c \in \mathbb{C}^m`, $`m \ge 1`, let $`y_c` be the normalized plane vortex whose zero divisor
has the symmetric coordinates $`c` ({name}`TauCeti.Vortex.normalizedVortex`), collisions of zeros
included, and let $`F_c : \mathbb{C}^m \to L^2(\mathbb{C}; \mathbb{R}^4)`,
$`v \mapsto [E_c^{-1} v]`, be its kernel frame ({name}`TauCeti.Vortex.normalizedVortexKernelFrame`):
an injective map onto the weak $`L^2` kernel $`K_c` of the gauge-fixed operator at $`y_c`, smooth in
$`c`. In Taubes's construction of Seiberg–Witten solutions near a pseudoholomorphic curve, the slow
variables are sections of the bundle of these kernels over the curve, written in divisor
coordinates, and the slow equations are obtained by projecting the equations onto the kernels. This
file supplies the metric of that bundle in divisor coordinates, the coordinates of the projection,
and their uniform bounds over compact windows of divisors.

*The metric.* The $`L^2` metric of the kernel bundle in divisor coordinates is the Gram form of
the frame,

$`g_c(v, w) = \langle F_c v, F_c w \rangle_{L^2}`

({forward}`TauCeti.Vortex.normalizedVortexKernelMetric`). It is symmetric, positive definite, since
the frame is injective ({forward}`TauCeti.Vortex.normalizedVortexKernelMetric_self_pos`), and smooth
in $`c` ({forward}`TauCeti.Vortex.contDiff_normalizedVortexKernelMetric`). This is the $`L^2` metric
on the moduli space of vortices, read in the symmetric coordinates of the divisor.

*The kernel coordinates.* The frame $`F_c` has a continuous left inverse, since it is injective with
a finite-dimensional domain ({forward}`TauCeti.Vortex.hasLeftInverse_normalizedVortexKernelFrame`).
Its orthogonal left inverse $`\kappa_c` ({name}`ContinuousLinearMap.orthogonalLeftInverse`), the
left inverse vanishing on the orthogonal complement of the kernel, gives the divisor coordinates of
the $`L^2`-orthogonal projection onto the kernel:

* $`\kappa_c(F_c(v)) = v`
  ({forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_apply`);
* $`F_c(\kappa_c(u))` is the orthogonal projection of $`u` onto $`K_c`
  ({forward}`TauCeti.Vortex.normalizedVortexKernelFrame_orthogonalLeftInverse_apply`), so
  $`\kappa_c` only sees that projection
  ({forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_starProjection`);
* $`\kappa_c u = 0` exactly when $`u` is orthogonal to $`K_c`
  ({forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_eq_zero_iff`), for
  instance when $`u` is the class of $`L_{y_c}^* \eta` for a compactly supported $`C^1` field
  $`\eta` (
  {forward (full := TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_eq_zero_of_ae_eq_gaugeFixedAdjoint)}`orthogonalLeftInverse_normalizedVortexKernelFrame_eq_zero_of_ae_eq_gaugeFixedAdjoint`);
* $`\kappa_c` is smooth in $`c`
  ({forward}`TauCeti.Vortex.contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame`), because
  the orthogonal left inverse is a smooth function of the operator
  ({name}`ContDiff.orthogonalLeftInverse`).
* $`\kappa_c(J(u)) = i \, \kappa_c(u)` for the complex structure $`J` of variations acting on $`L^2`
  fields
  ({forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_compLpL_apply`),
  because $`K_c` reduces $`J` ({name}`TauCeti.Vortex.isReducing_weakGaugeFixedKernel_compLpL`).

These are the coordinates in which the slow component of an $`L^2` field is read as a tangent vector
of the divisor space. The projection $`\Pi_c = F_c \circ \kappa_c` itself is smooth in $`c`
({forward}`TauCeti.Vortex.contDiff_starProjection_weakGaugeFixedKernel_normalizedVortex`).

*Compact windows.* A continuous family of operators with a continuous family of left inverses
distorts norms by a uniformly bounded factor over a compact parameter set
({name}`IsCompact.exists_norm_apply_le_and_norm_le`). With the left inverses $`\kappa_c`, over every
compact window $`S` of divisor coordinates, collisions included,

$`C^{-1} |v| \le \|F_c v\|_{L^2} \le C |v|`, $`C^{-1} |v|^2 \le g_c(v, v) \le C |v|^2`,
$`|\kappa_c u| \le C \|u\|_{L^2}`

for one constant $`C` and all $`c \in S`
({forward}`TauCeti.Vortex.exists_norm_normalizedVortexKernelFrame_apply_le_and_norm_le`,
{forward}`TauCeti.Vortex.exists_normalizedVortexKernelMetric_self_le_and_le`,
{forward}`TauCeti.Vortex.exists_norm_orthogonalLeftInverse_normalizedVortexKernelFrame_apply_le`).
So on compact windows the $`L^2` norm of a slow variable and the norm of its divisor coordinates are
uniformly equivalent. No such bound is claimed over the whole noncompact divisor space. Along a
moving divisor $`\sigma` and a family $`u` of $`L^2` fields, the derivative of the slow components
$`\Pi_{\sigma y} (u y)` differs from the slow component of the derivative of $`u` by at most
$`C |\partial\sigma| \|u\|`, with $`C` depending only on the window
({forward (full := TauCeti.Vortex.exists_forall_norm_fderiv_starProjection_weakGaugeFixedKernel_normalizedVortex_sub_le)}`exists_forall_norm_fderiv_starProjection_weakGaugeFixedKernel_normalizedVortex_sub_le`).

## Main definitions

* {forward}`TauCeti.Vortex.normalizedVortexKernelMetric`: the $`L^2` metric $`g_c` of the kernel
  bundle in divisor coordinates.

## Main results

* {forward}`TauCeti.Vortex.normalizedVortexKernelMetric_self_pos`,
  {forward}`TauCeti.Vortex.contDiff_normalizedVortexKernelMetric`: $`g_c` is positive definite and
  smooth in $`c`.
* {forward}`TauCeti.Vortex.normalizedVortexKernelFrame_orthogonalLeftInverse_apply`:
  $`F_c \circ \kappa_c` is the orthogonal projection onto the weak kernel.
* {forward}`TauCeti.Vortex.contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame`: $`\kappa_c`
  is smooth in $`c`.
* {forward}`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_compLpL_apply`: the
  kernel coordinates carry the complex structure of variations to multiplication by $`i`.
* {forward}`TauCeti.Vortex.contDiff_starProjection_weakGaugeFixedKernel_normalizedVortex`: the
  projection $`\Pi_c` onto the weak kernel is smooth in $`c`.
* {forward}`TauCeti.Vortex.exists_norm_normalizedVortexKernelFrame_apply_le_and_norm_le`,
  {forward}`TauCeti.Vortex.exists_normalizedVortexKernelMetric_self_le_and_le`,
  {forward}`TauCeti.Vortex.exists_norm_orthogonalLeftInverse_normalizedVortexKernelFrame_apply_le`:
  uniform bounds over compact windows of divisors.
* {forward (full := TauCeti.Vortex.exists_forall_norm_fderiv_starProjection_weakGaugeFixedKernel_normalizedVortex_sub_le)}`exists_forall_norm_fderiv_starProjection_weakGaugeFixedKernel_normalizedVortex_sub_le`:
  the commutator of the moving projection with derivatives is bounded by the velocity of the
  divisor.

## References

* T. M. Samols, _Vortex scattering_, Comm. Math. Phys. 145 (1992), 149–179 (the $`L^2` metric on
  the moduli space of vortices).
* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped RealInnerProductSpace ContDiff

namespace TauCeti.Vortex

local notation "L²ℝ⁴" => Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)

/-- The complex structure `J` of variations as a bounded operator on `ℝ⁴`. -/
local notation "Jℝ⁴" =>
  (variationComplexStructure : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

variable {m : ℕ} (hm : 0 < m)

/-! ### The metric -/

section Metric

/-- *The $`L^2` metric of the vortex kernel bundle in divisor coordinates*: the inner product
$`g_c(v, w) = \langle F_c v, F_c w \rangle` in $`L^2(\mathbb{C}; \mathbb{R}^4)` of the kernel fields
at the normalized vortex $`y_c` whose divisor coordinates are $`v` and $`w`, where $`F_c` is the
kernel frame ({name}`TauCeti.Vortex.normalizedVortexKernelFrame`). -/
def normalizedVortexKernelMetric (c : Fin m → ℂ) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (normalizedVortexKernelFrame hm c) (normalizedVortexKernelFrame hm c)

/-- The kernel metric is the $`L^2` inner product of the kernel fields. -/
@[simp]
theorem normalizedVortexKernelMetric_apply (c v w : Fin m → ℂ) :
    normalizedVortexKernelMetric hm c v w =
      ⟪normalizedVortexKernelFrame hm c v, normalizedVortexKernelFrame hm c w⟫ :=
  (rfl)

/-- The kernel metric is symmetric. -/
theorem normalizedVortexKernelMetric_comm (c v w : Fin m → ℂ) :
    normalizedVortexKernelMetric hm c v w = normalizedVortexKernelMetric hm c w v := by
  simp only [normalizedVortexKernelMetric_apply, real_inner_comm]

/-- The kernel metric of a vector with itself is the squared $`L^2` norm of its kernel field. -/
theorem normalizedVortexKernelMetric_self (c v : Fin m → ℂ) :
    normalizedVortexKernelMetric hm c v v = ‖normalizedVortexKernelFrame hm c v‖ ^ 2 := by
  rw [normalizedVortexKernelMetric_apply, real_inner_self_eq_norm_sq]

/-- *The kernel metric is positive definite*, since the kernel frame is injective. -/
theorem normalizedVortexKernelMetric_self_pos (c : Fin m → ℂ) {v : Fin m → ℂ} (hv : v ≠ 0) :
    0 < normalizedVortexKernelMetric hm c v v := by
  rw [normalizedVortexKernelMetric_self]
  exact pow_pos (norm_pos_iff.2
    ((map_ne_zero_iff _ (normalizedVortexKernelFrame_injective hm c)).2 hv)) 2

/-- *The kernel metric is smooth in the divisor*, in operator norm, collisions of zeros
included. -/
theorem contDiff_normalizedVortexKernelMetric :
    ContDiff ℝ ∞ (normalizedVortexKernelMetric hm) := by
  have hF := contDiff_normalizedVortexKernelFrame hm
  refine contDiff_clm_apply_iff.2 fun v ↦ contDiff_clm_apply_iff.2 fun w ↦ ?_
  simp only [normalizedVortexKernelMetric_apply]
  exact (hF.clm_apply contDiff_const).inner ℝ (hF.clm_apply contDiff_const)

end Metric

/-! ### The kernel coordinates -/

section Coord

/-- The kernel frame at $`y_c` has a continuous left inverse: it is injective, with a
finite-dimensional domain. -/
theorem hasLeftInverse_normalizedVortexKernelFrame (c : Fin m → ℂ) :
    (normalizedVortexKernelFrame hm c).HasLeftInverse :=
  .of_injective_of_finiteDimensional_domain (normalizedVortexKernelFrame_injective hm c)

/-- The kernel coordinates invert the kernel frame: $`\kappa_c(F_c(v)) = v`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_apply (c v : Fin m → ℂ) :
    (normalizedVortexKernelFrame hm c).orthogonalLeftInverse (normalizedVortexKernelFrame hm c v) =
      v :=
  ContinuousLinearMap.orthogonalLeftInverse_apply_self
    (hasLeftInverse_normalizedVortexKernelFrame hm c) v

/-- *The kernel coordinates are the coordinates of the orthogonal projection onto the weak kernel*:
for the orthogonal left inverse $`\kappa_c` of the kernel frame $`F_c`, $`F_c(\kappa_c(u))` is the
$`L^2`-orthogonal projection of {lean}`u` onto the weak $`L^2` kernel of the gauge-fixed operator at
$`y_c`. -/
theorem normalizedVortexKernelFrame_orthogonalLeftInverse_apply (c : Fin m → ℂ) (u : L²ℝ⁴) :
    normalizedVortexKernelFrame hm c ((normalizedVortexKernelFrame hm c).orthogonalLeftInverse u) =
      (weakGaugeFixedKernel (normalizedVortex c)).starProjection u := by
  have h := hasLeftInverse_normalizedVortexKernelFrame hm c
  have := h.hasOrthogonalProjection_range
  simp only [← range_normalizedVortexKernelFrame hm c]
  exact congr($(ContinuousLinearMap.comp_orthogonalLeftInverse_eq_starProjection h) u)

/-- *The kernel coordinates carry the complex structure of variations to multiplication by $`i`.*
For the orthogonal left inverse $`\kappa_c` of the kernel frame at $`y_c`,
$`\kappa_c(J(u)) = i \, \kappa_c(u)` for every $`L^2` field {lean}`u`: the projection onto the weak
kernel commutes with $`J`, which acts on the kernel as $`i` does on divisor coordinates. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_compLpL_apply (c : Fin m → ℂ)
    (u : L²ℝ⁴) :
    (normalizedVortexKernelFrame hm c).orthogonalLeftInverse ((Jℝ⁴).compLpL 2 volume u) =
      Complex.I • (normalizedVortexKernelFrame hm c).orthogonalLeftInverse u := by
  refine normalizedVortexKernelFrame_injective hm c ?_
  have hcomm := (Submodule.isReducing_coe_iff_commute_starProjection.1
    (isReducing_weakGaugeFixedKernel_compLpL hm c)).eq
  rw [normalizedVortexKernelFrame_orthogonalLeftInverse_apply,
    ← compLpL_normalizedVortexKernelFrame_apply,
    normalizedVortexKernelFrame_orthogonalLeftInverse_apply]
  exact congr($hcomm u)

/-- The kernel coordinates only see the kernel component: the orthogonal left inverse $`\kappa_c` of
the kernel frame is unchanged by the orthogonal projection onto the weak kernel. -/
@[simp]
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_starProjection (c : Fin m → ℂ)
    (u : L²ℝ⁴) :
    (normalizedVortexKernelFrame hm c).orthogonalLeftInverse
        ((weakGaugeFixedKernel (normalizedVortex c)).starProjection u) =
      (normalizedVortexKernelFrame hm c).orthogonalLeftInverse u := by
  have h := hasLeftInverse_normalizedVortexKernelFrame hm c
  have := h.hasOrthogonalProjection_range
  simp only [← range_normalizedVortexKernelFrame hm c]
  exact ContinuousLinearMap.orthogonalLeftInverse_starProjection_range h u

/-- *The kernel coordinates vanish exactly on the orthogonal complement of the weak kernel.* -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_eq_zero_iff (c : Fin m → ℂ) (u : L²ℝ⁴) :
    (normalizedVortexKernelFrame hm c).orthogonalLeftInverse u = 0 ↔
      u ∈ (weakGaugeFixedKernel (normalizedVortex c))ᗮ := by
  rw [← range_normalizedVortexKernelFrame hm c, ← ContinuousLinearMap.ker_orthogonalLeftInverse
    (hasLeftInverse_normalizedVortexKernelFrame hm c), LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

/-- *The kernel coordinates vanish on the adjoint of a compactly supported field.* For a compactly
supported $`C^1` field {lean}`η`, the class of $`L_{y_c}^* \eta` is $`L^2`-orthogonal to the weak
kernel at $`y_c`, whose elements are classical kernel fields, so its kernel coordinates vanish. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_eq_zero_of_ae_eq_gaugeFixedAdjoint
    (c : Fin m → ℂ) {η : ℂ → EuclideanSpace ℝ (Fin 4)} (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η)
    {u : L²ℝ⁴} (hu : u =ᵐ[volume] gaugeFixedAdjoint (normalizedVortex c) η) :
    (normalizedVortexKernelFrame hm c).orthogonalLeftInverse u = 0 := by
  rw [orthogonalLeftInverse_normalizedVortexKernelFrame_eq_zero_iff,
    ← range_normalizedVortexKernelFrame hm c, Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  have hy := mem_gaugeFixedKernel.1 ((normalizedVortexKernelEquiv hm c).symm v).property
  rw [ContinuousLinearMap.coe_coe, normalizedVortexKernelFrame_apply, gaugeFixedKernelToLp_apply,
    L2.toLp_inner_of_ae_eq _ hu]
  exact integral_inner_gaugeFixedAdjoint_eq_zero (hy.1.of_le one_le_two) hη (.inr hηc) hy.2.2

/-- *The kernel coordinates are smooth in the divisor*: the orthogonal left inverse of the
kernel frame at $`y_c` is a smooth function of $`c`, in operator norm, collisions of zeros
included. -/
theorem contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame :
    ContDiff ℝ ∞ fun c ↦ (normalizedVortexKernelFrame hm c).orthogonalLeftInverse :=
  (contDiff_normalizedVortexKernelFrame hm).orthogonalLeftInverse
    (hasLeftInverse_normalizedVortexKernelFrame hm)

/-- *The projection onto the moving kernel is smooth in the divisor*: the $`L^2`-orthogonal
projection $`\Pi_c` onto the weak $`L^2` kernel of the gauge-fixed operator at $`y_c` is a smooth
function of $`c`, in operator norm, collisions of zeros included. For $`m \ge 1` it is
$`F_c \circ \kappa_c`; for $`m = 0` the divisor space is a point. -/
theorem contDiff_starProjection_weakGaugeFixedKernel_normalizedVortex :
    ContDiff ℝ ∞ fun c : Fin m → ℂ ↦
      (weakGaugeFixedKernel (normalizedVortex c)).starProjection := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- The divisor space `Fin 0 → ℂ` is a point.
    have h : (fun c : Fin 0 → ℂ ↦ (weakGaugeFixedKernel (normalizedVortex c)).starProjection) =
        fun _ ↦ (weakGaugeFixedKernel (normalizedVortex (0 : Fin 0 → ℂ))).starProjection :=
      funext fun c ↦ by rw [Subsingleton.elim c 0]
    rw [h]
    exact contDiff_const
  have h : (fun c : Fin m → ℂ ↦ (weakGaugeFixedKernel (normalizedVortex c)).starProjection) =
      fun c ↦ (normalizedVortexKernelFrame hm c).comp
        (normalizedVortexKernelFrame hm c).orthogonalLeftInverse :=
    funext fun c ↦ ContinuousLinearMap.ext fun u ↦
      (normalizedVortexKernelFrame_orthogonalLeftInverse_apply hm c u).symm
  rw [h]
  exact (contDiff_normalizedVortexKernelFrame hm).clm_comp
    (contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame hm)

end Coord

/-! ### Uniform bounds over compact windows of divisors -/

section Compact

variable {S : Set (Fin m → ℂ)}

/-- *The kernel frame is uniformly bi-Lipschitz over a compact window of divisors.* For a
compact set {lean}`S` of divisor coordinates, collisions included, there is $`C \ge 1` such that
$`\|F_c v\| \le C |v|` and $`|v| \le C \|F_c v\|` for every $`c \in S` and every $`v`. -/
theorem exists_norm_normalizedVortexKernelFrame_apply_le_and_norm_le (hS : IsCompact S) :
    ∃ C, 1 ≤ C ∧ ∀ c ∈ S, ∀ v, ‖normalizedVortexKernelFrame hm c v‖ ≤ C * ‖v‖ ∧
      ‖v‖ ≤ C * ‖normalizedVortexKernelFrame hm c v‖ :=
  hS.exists_norm_apply_le_and_norm_le
    (contDiff_normalizedVortexKernelFrame hm).continuous.continuousOn
    (contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame hm).continuous.continuousOn
    fun c _ ↦ ContinuousLinearMap.orthogonalLeftInverse_comp_self
      (hasLeftInverse_normalizedVortexKernelFrame hm c)

/-- *The kernel metric is uniformly equivalent to the Euclidean metric over a compact window of
divisors.* For a compact set {lean}`S` of divisor coordinates, collisions included, there is
$`C \ge 1` such that $`g_c(v, v) \le C |v|^2` and $`|v|^2 \le C g_c(v, v)` for every $`c \in S` and
every $`v`. -/
theorem exists_normalizedVortexKernelMetric_self_le_and_le (hS : IsCompact S) :
    ∃ C, 1 ≤ C ∧ ∀ c ∈ S, ∀ v, normalizedVortexKernelMetric hm c v v ≤ C * ‖v‖ ^ 2 ∧
      ‖v‖ ^ 2 ≤ C * normalizedVortexKernelMetric hm c v v := by
  obtain ⟨C, hC, h⟩ := exists_norm_normalizedVortexKernelFrame_apply_le_and_norm_le hm hS
  refine ⟨C ^ 2, one_le_pow₀ hC, fun c hc v ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := h c hc v
  rw [normalizedVortexKernelMetric_self, ← mul_pow, ← mul_pow]
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) h₁ 2, pow_le_pow_left₀ (norm_nonneg _) h₂ 2⟩

/-- *The kernel coordinates are uniformly bounded over a compact window of divisors.* For a compact
set {lean}`S` of divisor coordinates there is $`C \ge 0` such that $`|\kappa_c u| \le C \|u\|` for
every $`c \in S` and every $`u \in L^2(\mathbb{C}; \mathbb{R}^4)`. -/
theorem exists_norm_orthogonalLeftInverse_normalizedVortexKernelFrame_apply_le
    (hS : IsCompact S) :
    ∃ C, 0 ≤ C ∧ ∀ c ∈ S, ∀ u,
      ‖(normalizedVortexKernelFrame hm c).orthogonalLeftInverse u‖ ≤ C * ‖u‖ :=
  hS.exists_forall_norm_apply_le_mul_norm
    (contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame hm).continuous.continuousOn

/-- *The commutator of the moving kernel projection is bounded by the velocity of the divisor.* Over
a compact window {lean}`S` of divisor coordinates there is a constant $`C` such that, for all
families $`\sigma` of divisor coordinates and $`u` of $`L^2` fields differentiable at $`x` with
$`\sigma x \in S`, the derivative in a direction $`d` of the projections $`\Pi_{\sigma y} (u y)`
onto the weak kernels at $`y_{\sigma y}` differs from the projection of the derivative of $`u` by at
most $`C |\partial_d \sigma| \|u(x)\|`. -/
theorem exists_forall_norm_fderiv_starProjection_weakGaugeFixedKernel_normalizedVortex_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hS : IsCompact S) :
    ∃ C, ∀ (σ : E → Fin m → ℂ) (u : E → L²ℝ⁴) (x d : E), σ x ∈ S → DifferentiableAt ℝ σ x →
      DifferentiableAt ℝ u x →
      ‖fderiv ℝ (fun y ↦ (weakGaugeFixedKernel (normalizedVortex (σ y))).starProjection (u y)) x d -
          (weakGaugeFixedKernel (normalizedVortex (σ x))).starProjection (fderiv ℝ u x d)‖ ≤
        C * ‖fderiv ℝ σ x d‖ * ‖u x‖ :=
  hS.exists_forall_norm_fderiv_clm_apply_sub_le
    (F := fun c : Fin m → ℂ ↦ (weakGaugeFixedKernel (normalizedVortex c)).starProjection)
    (by simp) fun _ _ ↦ contDiff_starProjection_weakGaugeFixedKernel_normalizedVortex.contDiffAt

end Compact

end TauCeti.Vortex
