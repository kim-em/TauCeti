/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Basic
import Mathlib.Analysis.Complex.Liouville
import scripts.DocRoles

set_option doc.verso true

/-!
# The reproducing kernel of a weighted Bergman space

For a Bergman measure $`\mu` on an open set $`U \subseteq \mathbb{C}`, point evaluations of the
holomorphic representatives are continuous on the scalar weighted Bergman space
{forward_lean}`TauCeti.weightedBergmanSpace ℂ U μ` ({name}`TauCeti.WeightedBergmanSpace.evalCLM`),
and the space is a Hilbert space. So it is a reproducing kernel Hilbert space of functions on $`U`,
in the sense of Mathlib's {name}`RKHS` ({forward}`TauCeti.WeightedBergmanSpace.instRKHS`), and
Mathlib's {name}`RKHS.kerFun` and {name}`RKHS.kernel` give its _Bergman kernel_: the kernel vector
$`K_w = \operatorname{kerFun}(\_, w, 1)` ({name}`RKHS.kerFun`) satisfies
$`f(w) = \langle K_w, f \rangle` for every $`f`, and
$`K(z, w) = \operatorname{kernel}(\_, z, w, 1) = K_w(z)` ({name}`RKHS.kernel`).

This file adds the facts specific to Bergman spaces:

* {forward}`TauCeti.WeightedBergmanSpace.representative_kerFun`: the holomorphic representative of
  $`K_w` takes the value $`K(z, w)` at $`z \in U`.
* {forward}`TauCeti.WeightedBergmanSpace.exists_lipschitzOnWith_eval`: near each point of $`U`,
  point evaluation is Lipschitz in the point for the operator norm, by the Cauchy estimates. Hence
  {forward}`TauCeti.WeightedBergmanSpace.continuous_kernel`: the Bergman kernel is jointly
  continuous on $`U \times U`.
* {forward}`TauCeti.WeightedBergmanSpace.representative_orthogonalProjectionOnto`: the orthogonal
  projection of $`L^2(\mu)` onto the Bergman space, the _Bergman projection_, is the integral
  operator $`(P f)(z) = \int \operatorname{conj}(K_z(\zeta)) f(\zeta) \, d\mu(\zeta)`.
* {forward}`TauCeti.WeightedBergmanSpace.hasSum_kernel` (from Mathlib's
  {name}`RKHS.hasSum_outerKernel_apply`): for every Hilbert basis $`(e_i)`,
  $`K(z, w) = \sum_i e_i(z) \operatorname{conj}(e_i(w))`.

On the weighted Bergman spaces of the upper half-plane, these are the reproducing kernels of the
holomorphic discrete series of $`\operatorname{PSL}_2(\mathbb{R})`.

## References

* Goodman–de la Harpe–Jones, _Coxeter Graphs and Towers of Algebras_, §3.3, pp. 142–148
  (square-integrable representations and the holomorphic discrete series of
  $`\operatorname{PSL}_2(\mathbb{R})`).
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate InnerProductSpace NNReal

namespace TauCeti.WeightedBergmanSpace

variable {U : Opens ℂ} {μ : Measure ℂ} [IsBergmanMeasure U μ]

/-- *Weighted Bergman spaces are reproducing kernel Hilbert spaces* of functions on {lean}`U`: an
element is the function $`z \mapsto \operatorname{representative}(u, z)`
({name}`TauCeti.WeightedBergmanSpace.representative`) on {lean}`U`, and point evaluations are
continuous ({name}`TauCeti.WeightedBergmanSpace.evalCLM`). -/
instance instRKHS : RKHS ℂ (weightedBergmanSpace ℂ U μ) U ℂ where
  coeCLM := ContinuousLinearMap.pi fun z : U ↦ evalCLM z.property
  coeCLM_injective u v h := ext fun x hx ↦ by
    simpa only [ContinuousLinearMap.pi_apply, evalCLM_apply] using congrFun h ⟨x, hx⟩

/-- The function coercion of the reproducing kernel Hilbert space structure is the family of
point evaluations {name}`TauCeti.WeightedBergmanSpace.evalCLM`. -/
theorem coeCLM_eq :
    RKHS.coeCLM ℂ (H := weightedBergmanSpace ℂ U μ) =
      ContinuousLinearMap.pi fun z : U ↦ evalCLM z.property :=
  (rfl)

/-- The function on {lean}`U` of an element of the weighted Bergman space is its holomorphic
representative. -/
@[simp]
theorem coe_eq_representative (u : weightedBergmanSpace ℂ U μ) (z : U) :
    u z = representative u z := by
  rw [← RKHS.coeCLM_apply (𝕜 := ℂ), coeCLM_eq, ContinuousLinearMap.pi_apply, evalCLM_apply]

/-- Point evaluation of the reproducing kernel Hilbert space is {name}`evalCLM`. -/
theorem eval_eq_evalCLM (z : U) :
    RKHS.eval (weightedBergmanSpace ℂ U μ) z = evalCLM z.property := by
  ext u
  rw [RKHS.eval_apply, coe_eq_representative, evalCLM_apply]

/-- *The reproducing property.* Pairing with the kernel vector
$`K_w = \operatorname{kerFun}(\_, w, 1)` ({name}`RKHS.kerFun`) evaluates the holomorphic
representative at {lean}`w`. -/
theorem kerFun_one_inner (w : U) (u : weightedBergmanSpace ℂ U μ) :
    ⟪RKHS.kerFun (weightedBergmanSpace ℂ U μ) w 1, u⟫_ℂ = representative u w := by
  rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one, coe_eq_representative]

/-- The value of the kernel vector $`K_w` at $`z \in U` is the Bergman kernel $`K(z, w)`. -/
@[simp]
theorem representative_kerFun (z w : U) :
    representative (RKHS.kerFun (weightedBergmanSpace ℂ U μ) w 1) z =
      RKHS.kernel (weightedBergmanSpace ℂ U μ) z w 1 := by
  rw [← coe_eq_representative, RKHS.kerFun_apply]

/-- *Bergman kernel expansion.* For every Hilbert basis $`(e_i)` of the weighted Bergman space,
$`K(z, w) = \sum_i e_i(z) \operatorname{conj}(e_i(w))`. -/
theorem hasSum_kernel {ι : Type*} (b : HilbertBasis ι ℂ (weightedBergmanSpace ℂ U μ)) (z w : U) :
    HasSum (fun i ↦ representative (b i) z * conj (representative (b i) w))
      (RKHS.kernel (weightedBergmanSpace ℂ U μ) z w 1) := by
  simpa [mul_comm] using RKHS.hasSum_outerKernel_apply b z w 1

/-- Near each point {lean}`z₀` of {lean}`U`, point evaluation on the weighted Bergman space is
Lipschitz in the point, for the operator norm: there are $`r > 0` with
$`\operatorname{ball}(z_0, r) \subseteq U` and a constant $`L` such that
$`z \mapsto \operatorname{eval}(\_, z)` ({name}`RKHS.eval`) is $`L`-Lipschitz on the points of
{lean}`U` in $`\operatorname{ball}(z_0, r)`. -/
theorem exists_lipschitzOnWith_eval {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ r > 0, ∃ L : ℝ≥0, ball z₀ r ⊆ U ∧
      LipschitzOnWith L (fun z : U ↦ RKHS.eval (weightedBergmanSpace ℂ U μ) z)
        ((↑) ⁻¹' ball z₀ r) := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 U.isOpen z₀ hz₀
  set r := R / 3 with hr
  have hr0 : 0 < r := by positivity
  have hcl : closedBall z₀ (2 * r) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hRU
  obtain ⟨C, hC0, hC⟩ := exists_norm_representative_le (F := ℂ) (μ := μ)
    (isCompact_closedBall z₀ (2 * r)) hcl
  refine ⟨r, hr0, (C / r).toNNReal, (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))).trans hcl,
    LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Subtype.dist_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [sub_apply, eval_eq_evalCLM, eval_eq_evalCLM, evalCLM_apply,
    evalCLM_apply, dist_eq_norm, mul_right_comm]
  have hdiff := differentiableOn_representative u
  refine Convex.norm_image_sub_le_of_norm_deriv_le (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_)
    (convex_ball z₀ r) hw hz
  · exact hdiff.differentiableAt (U.isOpen.mem_nhds
      (hcl (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hζ)))
  · have hsub : closedBall ζ r ⊆ closedBall z₀ (2 * r) := by
      refine closedBall_subset_closedBall' ?_
      have := mem_ball.1 hζ
      linarith
    have hd : DiffContOnCl ℂ (representative u) (ball ζ r) :=
      (hdiff.mono (hsub.trans hcl)).diffContOnCl_ball le_rfl
    rw [div_mul_eq_mul_div]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hd
      fun ξ hξ ↦ hC u ξ (hsub (sphere_subset_closedBall hξ))

/-- Point evaluation on the weighted Bergman space depends continuously on the point, for the
operator norm. -/
theorem continuous_eval :
    Continuous fun z : U ↦ RKHS.eval (weightedBergmanSpace ℂ U μ) z := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
  obtain ⟨r, hr, L, -, hL⟩ := exists_lipschitzOnWith_eval (μ := μ) z₀.property
  exact hL.continuousOn.continuousAt
    (continuous_subtypeVal.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr))

/-- *The Bergman kernel is jointly continuous* on $`U \times U`. -/
theorem continuous_kernel :
    Continuous fun p : U × U ↦ RKHS.kernel (weightedBergmanSpace ℂ U μ) p.1 p.2 :=
  (RKHS.continuous_kernel_iff_continuous_eval _).2 continuous_eval

/-- *The Bergman projection is an integral operator.* For $`f \in L^2(\mu)` and $`z \in U`, the
holomorphic representative of the orthogonal projection of {lean}`f` onto the weighted Bergman space
takes the value $`\int \operatorname{conj}(K_z(\zeta)) f(\zeta) \, d\mu(\zeta)` at {lean}`z`, where
$`K_z` is the kernel vector; for $`\zeta \in U`, $`\operatorname{conj}(K_z(\zeta)) = K(z, \zeta)`
({name (scope := "TauCeti.Analysis.InnerProductSpace.Reproducing")}`RKHS.kernel_one_eq_conj`). -/
theorem representative_orthogonalProjectionOnto (f : Lp ℂ 2 μ) (z : U) :
    representative ((weightedBergmanSpace ℂ U μ).orthogonalProjectionOnto f) z =
      ∫ ζ, conj (representative (RKHS.kerFun (weightedBergmanSpace ℂ U μ) z 1) ζ) * f ζ ∂μ := by
  rw [← kerFun_one_inner, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq_representative (RKHS.kerFun (weightedBergmanSpace ℂ U μ) z 1)]
    with ζ hζ
  rw [hζ, RCLike.inner_apply, mul_comm]

end TauCeti.WeightedBergmanSpace
