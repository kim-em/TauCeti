/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayRegularization.Bounds
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Analysis.PDE.HeatKernel.WeakHessian
import TauCeti.Analysis.PDE.Incompressible.Convective.Planar
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularized solutions with initial values in $`H^1`

For a scalar kernel $`\rho \in L^2(E; \mathbb{R})` and $`w \in H^1_{\sigma}(E)`, the mollified
velocity $`\rho \star w` is bounded, so the convective term $`((\rho \star w) \cdot \nabla) w` of
Leray's regularized equations is a field in $`L^2(E; E)`,
{forward}`TauCeti.SolenoidalW1p.lerayConvection`. A weak solution of the regularized equations is
then a weak solution of the linear Stokes system with the force
$`f - ((\rho \star u) \cdot \nabla) u`, and the maximal regularity of the linear Stokes system
applies to it.

In dimension two this gives bounds on $`\|\nabla u\|_{L^{\infty}(L^2)}` and
$`\|\Delta u\|_{L^2(L^2)}` that do not depend on the kernel, as long as $`\|\rho\|_1 \le 1`: the
nonlinear term of the $`H^1` energy identity is absorbed by Ladyzhenskaya's inequality, and
Grönwall's inequality closes the estimate.

## Main results

* {forward}`TauCeti.SolenoidalW1p.lerayConvection`: the field $`((\rho \star w) \cdot \nabla) w`,
  with {forward}`TauCeti.SolenoidalW1p.inner_lerayConvection_toLpL`: it represents Leray's
  regularized convective term on $`H^1_{\sigma}(E)`.
* {forward}`TauCeti.IsLerayRegularizedSolution.isLinearStokesSolution`: a weak solution of the
  regularized equations solves the linear Stokes system with the force
  $`f - ((\rho \star u) \cdot \nabla) u`.
* {forward}`TauCeti.SolenoidalW1p.two_mul_abs_inner_lerayConvection_le_of_finrank_eq_two`: in
  dimension two,
  $`2 |\langle \Delta w, ((\rho \star w) \cdot \nabla) w \rangle| \le \nu \|\Delta w\|^2 + 32 \nu^{-3} \|w\|^2 \|\nabla w\|^4`
  when $`\|\rho\|_1 \le 1`.
* {forward}`TauCeti.IsLerayRegularizedSolution.exists_bound_of_finrank_eq_two`: in dimension two,
  with an initial value in $`H^1_{\sigma}` and a force in $`L^2(L^2)`, the solutions of the
  regularized equations satisfy $`\|\nabla u(t)\|^2 \le K` for almost every $`t` and
  $`\int \|\Delta u\|^2 \le K`, with $`K` independent of the kernel.

## References

* O. A. Ladyzhenskaya, _The Mathematical Theory of Viscous Incompressible Flow_, 2nd ed., Gordon and
  Breach, 1969, Chapter 6, §4.
* J. C. Robinson, J. L. Rodrigo, W. Sadowski, _The Three-Dimensional Navier–Stokes Equations_,
  Cambridge University Press, 2016, §6.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set Filter TopologicalSpace ContinuousLinearMap SolenoidalW1p
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace SolenoidalW1p

section Convection

variable {μ : Measure E} [μ.IsAddHaarMeasure]

/-- *Leray's regularized convective field.* For a scalar kernel $`\rho \in L^2(E; \mathbb{R})` and
$`w \in H^1_{\sigma}(E)`, the field $`((\rho \star w) \cdot \nabla) w` in $`L^2(E; E)`: the
mollified velocity $`\rho \star w` is bounded and $`\nabla w` is square integrable. -/
def lerayConvection (ρ : Lp ℝ 2 μ) (w : SolenoidalW1p E 2 μ) : Lp E 2 μ :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL μ 2 ∞ 2 (weakFDerivL E 2 μ w)
    (lerayVelocityL ρ (toLpL E 2 μ w : Lp E 2 μ))

/-- Leray's regularized convective field is $`x \mapsto \nabla w(x) ((\rho \star w)(x))`. -/
theorem coeFn_lerayConvection (ρ : Lp ℝ 2 μ) (w : SolenoidalW1p E 2 μ) :
    lerayConvection ρ w =ᵐ[μ] fun x ↦
      weakFDerivL E 2 μ w x (lerayVelocityL ρ (toLpL E 2 μ w : Lp E 2 μ) x) :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).coeFn_holder _ _

/-- $`\|((\rho \star w) \cdot \nabla) w\|_2 \le \|\rho\|_2 \|w\|_2 \|\nabla w\|_2`. -/
theorem norm_lerayConvection_le (ρ : Lp ℝ 2 μ) (w : SolenoidalW1p E 2 μ) :
    ‖lerayConvection ρ w‖ ≤ ‖ρ‖ * ‖toLpL E 2 μ w‖ * ‖weakFDerivL E 2 μ w‖ := by
  refine ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).norm_holder_apply_apply_le _ _).trans ?_
  calc _ ≤ 1 * ‖weakFDerivL E 2 μ w‖ * (‖ρ‖ * ‖(toLpL E 2 μ w : Lp E 2 μ)‖) := by
        gcongr
        · exact norm_id_le
        · exact norm_lerayVelocityL_apply_le ρ _
    _ = ‖ρ‖ * ‖toLpL E 2 μ w‖ * ‖weakFDerivL E 2 μ w‖ := by
        rw [Submodule.norm_coe]
        ring

/-- Leray's regularized convective field depends continuously on $`w \in H^1_{\sigma}(E)`. -/
theorem continuous_lerayConvection (ρ : Lp ℝ 2 μ) :
    Continuous (lerayConvection (E := E) ρ) :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL μ 2 ∞ 2).continuous₂.comp
    ((weakFDerivL E 2 μ).continuous.prodMk ((lerayVelocityL ρ).continuous.comp
      (continuous_subtypeVal.comp (toLpL E 2 μ).continuous)))

/-- *The convective field represents the convective term.* Tested against $`v \in H^1_{\sigma}(E)`,
the field $`((\rho \star w) \cdot \nabla) w` gives Leray's regularized convective term
$`\mathbb{P} ((\rho \star w) \cdot \nabla) w`. -/
theorem inner_lerayConvection_toLpL (ρ : Lp ℝ 2 μ) (w v : SolenoidalW1p E 2 μ) :
    ⟪lerayConvection ρ w, (toLpL E 2 μ v : Lp E 2 μ)⟫_ℝ =
      lerayConvectiveL ρ (toLpL E 2 μ w) (toLpL E 2 μ w) v := by
  rw [lerayConvectiveL_apply_apply,
    convectiveL_apply_toLpL_apply (lerayVelocityL_mem_solenoidalLp ρ (toLpL E 2 μ w).property),
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lerayConvection ρ w] with x hx
  rw [hx]

end Convection

/-! ### The convective term in the plane -/

section Planar

/-- *The nonlinear term of the $`H^1` estimate in the plane.* In dimension two, let $`\nu > 0`, let
the kernel satisfy $`\|\rho\|_1 \le 1`, and let $`w \in H^1_{\sigma}(E)` have Laplacian
$`L \in L^2`. Then
$`2 |\langle L, ((\rho \star w) \cdot \nabla) w \rangle| \le \nu \|L\|^2 + 32 \nu^{-3} \|w\|^2 \|\nabla w\|^4`:
the Hessian of {lean}`w` is controlled by {lean}`L`, and $`\|\rho \star w\|_4 \le \|w\|_4` with
Ladyzhenskaya's inequality $`\|w\|_4^2 \le \|w\|_2 \|\nabla w\|_2`. -/
theorem two_mul_abs_inner_lerayConvection_le_of_finrank_eq_two (hE : finrank ℝ E = 2) {ν : ℝ}
    (hν : 0 < ν) {ρ : Lp ℝ 2 (volume : Measure E)} (hρ : eLpNorm ρ 1 volume ≤ 1)
    (w : SolenoidalW1p E 2 volume) {L : Lp E 2 (volume : Measure E)}
    (hL : ((toLpL E 2 volume w : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) :
    2 * |⟪L, lerayConvection ρ w⟫_ℝ| ≤
      ν * ‖L‖ ^ 2 + 32 / ν ^ 3 * ‖toLpL E 2 volume w‖ ^ 2 * ‖weakFDerivL E 2 volume w‖ ^ 4 := by
  have hu := hasWeakFDerivOn w
  obtain ⟨V, hUV, hV2, htr⟩ :=
    hu.exists_hasWeakFDerivOn_of_mem_graph_weakLaplacianLp (ae_eq_refl _) hL
  -- Ladyzhenskaya: `‖w‖₄² ≤ ‖w‖₂ ‖∇w‖₂`, and `‖ρ ⋆ w‖₄ ≤ ‖ρ‖₁ ‖w‖₄ ≤ ‖w‖₄`.
  have hlad := hu.eLpNorm_four_sq_le_of_finrank_eq_two hE (Lp.memLp _) (Lp.memLp _)
  have hfin : eLpNorm (toLpL E 2 volume w : Lp E 2 (volume : Measure E)) 2 volume *
      eLpNorm (weakFDerivL E 2 volume w) 2 volume ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.memLp _).eLpNorm_ne_top (Lp.memLp _).eLpNorm_ne_top
  have hu4 : eLpNorm (toLpL E 2 volume w : Lp E 2 (volume : Measure E)) 4 volume ≠ ∞ := by
    intro h4
    rw [h4, ENNReal.top_pow two_ne_zero] at hlad
    exact hfin (top_le_iff.1 hlad)
  have hb4 : eLpNorm (lerayVelocityL ρ (toLpL E 2 volume w : Lp E 2 (volume : Measure E))) 4
      volume ≤ eLpNorm (toLpL E 2 volume w : Lp E 2 (volume : Measure E)) 4 volume :=
    (eLpNorm_lerayVelocityL_apply_le ρ _ (by norm_num)).trans
      (mul_le_of_le_one_left (by positivity) hρ)
  have hbm : MemLp (lerayVelocityL ρ (toLpL E 2 volume w : Lp E 2 (volume : Measure E))) 4
      volume := (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hb4.trans_lt hu4.lt_top)
  have key := two_mul_abs_integral_inner_apply_le_of_finrank_eq_two hE hν hu hUV (Lp.memLp _) hV2
    hbm (stdOrthonormalBasis ℝ E)
  rw [eLpNorm_congr_ae (htr _), ← Lp.norm_def, ← Lp.norm_def (weakFDerivL E 2 volume w)] at key
  have hint : ∫ x, ⟪weakFDerivL E 2 volume w x
        (lerayVelocityL ρ (toLpL E 2 volume w : Lp E 2 (volume : Measure E)) x),
        ∑ i, V x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)⟫_ℝ =
      ⟪L, lerayConvection ρ w⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [htr (stdOrthonormalBasis ℝ E), coeFn_lerayConvection ρ w] with x hx hc
    rw [hx, hc, real_inner_comm]
  rw [hint] at key
  -- In real numbers: `‖ρ ⋆ w‖₄⁴ ≤ ‖w‖₄⁴ ≤ (‖w‖₂ ‖∇w‖₂)²`.
  have hA := ENNReal.toReal_mono hfin hlad
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def,
    Submodule.norm_coe] at hA
  have hB := ENNReal.toReal_mono hu4 hb4
  have h4 : (eLpNorm (lerayVelocityL ρ (toLpL E 2 volume w : Lp E 2 (volume : Measure E))) 4
      volume).toReal ^ 4 ≤ (‖toLpL E 2 volume w‖ * ‖weakFDerivL E 2 volume w‖) ^ 2 :=
    calc _ ≤ (eLpNorm (toLpL E 2 volume w : Lp E 2 (volume : Measure E)) 4 volume).toReal ^ 4 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg hB 4
      _ = ((eLpNorm (toLpL E 2 volume w : Lp E 2 (volume : Measure E)) 4
            volume).toReal ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hA 2
  calc _ ≤ _ := key
    _ ≤ ν * ‖L‖ ^ 2 + 32 / ν ^ 3 * (‖toLpL E 2 volume w‖ * ‖weakFDerivL E 2 volume w‖) ^ 2 *
          ‖weakFDerivL E 2 volume w‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- *The pointwise $`H^1` energy inequality in the plane.* In dimension two, let $`\nu > 0`,
$`\|\rho\|_1 \le 1`, $`w \in H^1_{\sigma}(E)` and $`f \in L^2`, and let $`D \in L^2_{\sigma}` be
such that $`L = \nu^{-1} (D - \mathbb{P} (f - ((\rho \star w) \cdot \nabla) w))` is the Laplacian of
{lean}`w`. Then
$`2 \langle \mathbb{P} (f - ((\rho \star w) \cdot \nabla) w) - D, D \rangle + \nu^2 \|L\|^2 \le 2 \|f\|^2 + 256 \nu^{-2} \|w\|^2 \|\nabla w\|^4`.
Along a solution of the regularized equations {lean}`D` is the time derivative, and the left side
bounds $`\frac{d}{dt} (\nu \|\nabla w\|^2) + \nu^2 \|\Delta w\|^2`. -/
theorem two_mul_inner_sub_add_le_of_finrank_eq_two (hE : finrank ℝ E = 2) {ν : ℝ} (hν : 0 < ν)
    {ρ : Lp ℝ 2 (volume : Measure E)} (hρ : eLpNorm ρ 1 volume ≤ 1) (w : SolenoidalW1p E 2 volume)
    (f : Lp E 2 (volume : Measure E)) (D : (solenoidalLp E 2 (volume : Measure E)).toSubmodule)
    (hD : ((toLpL E 2 volume w : Lp E 2 (volume : Measure E)), ν⁻¹ • ((D : Lp E 2 volume) -
      lerayProjection volume (f - lerayConvection ρ w))) ∈ (weakLaplacianLp E E 2).graph) :
    2 * ⟪solenoidalProjection volume (f - lerayConvection ρ w) - D, D⟫_ℝ +
        ν ^ 2 * ‖ν⁻¹ • ((D : Lp E 2 volume) - lerayProjection volume (f - lerayConvection ρ w))‖ ^ 2
      ≤ 2 * ‖f‖ ^ 2 +
        256 / ν ^ 2 * ‖toLpL E 2 volume w‖ ^ 2 * ‖weakFDerivL E 2 volume w‖ ^ 4 := by
  have hmem := (ν⁻¹ • (D - solenoidalProjection volume (f - lerayConvection ρ w)) :
    (solenoidalLp E 2 (volume : Measure E)).toSubmodule).property
  rw [Submodule.coe_inner, Submodule.coe_sub, coe_solenoidalProjection]
  rw [Submodule.coe_smul, Submodule.coe_sub, coe_solenoidalProjection] at hmem
  obtain ⟨P, hP⟩ : ∃ P, lerayProjection volume (f - lerayConvection ρ w) = P := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, ν⁻¹ • ((D : Lp E 2 (volume : Measure E)) - P) = L := ⟨_, rfl⟩
  rw [hP, hL] at hD hmem ⊢
  have hLP : ⟪L, P⟫_ℝ = ⟪L, f⟫_ℝ - ⟪L, lerayConvection ρ w⟫_ℝ := by
    rw [← hP, ← inner_lerayProjection_left_eq_right, lerayProjection_eq_self_iff.2 hmem,
      inner_sub_right]
  have hνL : ν • L = (D : Lp E 2 (volume : Measure E)) - P := by
    rw [← hL, smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
  have hinner : ⟪P - D, (D : Lp E 2 (volume : Measure E))⟫_ℝ =
      -ν * (⟪L, f⟫_ℝ - ⟪L, lerayConvection ρ w⟫_ℝ) - ν ^ 2 * ‖L‖ ^ 2 := by
    have hPD : P - (D : Lp E 2 (volume : Measure E)) = -(ν • L) := by rw [hνL]; abel
    have hDD : (D : Lp E 2 (volume : Measure E)) = P + ν • L := by rw [hνL]; abel
    rw [hPD, hDD, inner_neg_left, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hLP]
    ring
  -- The forcing term: `-2 ν ⟪L, f⟫ ≤ ν² ‖L‖² / 2 + 2 ‖f‖²`.
  have hx : -(2 * ν * ⟪L, f⟫_ℝ) ≤ ν ^ 2 / 2 * ‖L‖ ^ 2 + 2 * ‖f‖ ^ 2 := by
    have h := (neg_le_abs ⟪L, f⟫_ℝ).trans (abs_real_inner_le_norm L f)
    nlinarith [sq_nonneg (ν * ‖L‖ - 2 * ‖f‖)]
  -- The convective term, absorbed with the constant `ν / 2`.
  have key := two_mul_abs_inner_lerayConvection_le_of_finrank_eq_two hE (half_pos hν) hρ w hD
  have h32 : (32 : ℝ) / (ν / 2) ^ 3 = 256 / ν ^ 3 := by
    field_simp
    ring
  rw [h32] at key
  have hy : 2 * ν * ⟪L, lerayConvection ρ w⟫_ℝ ≤ ν ^ 2 / 2 * ‖L‖ ^ 2 +
      256 / ν ^ 2 * ‖toLpL E 2 volume w‖ ^ 2 * ‖weakFDerivL E 2 volume w‖ ^ 4 :=
    calc 2 * ν * ⟪L, lerayConvection ρ w⟫_ℝ = ν * (2 * ⟪L, lerayConvection ρ w⟫_ℝ) := by ring
      _ ≤ ν * (2 * |⟪L, lerayConvection ρ w⟫_ℝ|) := by gcongr; exact le_abs_self _
      _ ≤ ν * (ν / 2 * ‖L‖ ^ 2 + 256 / ν ^ 3 * ‖toLpL E 2 volume w‖ ^ 2 *
            ‖weakFDerivL E 2 volume w‖ ^ 4) := mul_le_mul_of_nonneg_left key hν.le
      _ = _ := by field_simp
  rw [hinner]
  linarith

end Planar

end SolenoidalW1p

/-! ### Regularized solutions are linear Stokes solutions -/

namespace IsLerayRegularizedSolution

section Stokes

variable {μ : Measure E} [μ.IsAddHaarMeasure] {ν a b : ℝ} {ρ : Lp ℝ 2 μ} {f : ℝ → Lp E 2 μ}
  {u : ℝ → SolenoidalW1p E 2 μ} {w : ℝ → (solenoidalLp E 2 μ).toSubmodule}

/-- *A regularized solution solves the linear Stokes system.* A weak solution {lean}`u` of Leray's
regularized equations is a weak solution of the linear Stokes system with the force
$`f - ((\rho \star u) \cdot \nabla) u` and no matrix force. -/
theorem isLinearStokesSolution (h : IsLerayRegularizedSolution ν ρ f a b u) :
    IsLinearStokesSolution ν (fun t ↦ f t - lerayConvection ρ (u t)) 0 a b u :=
  ⟨h.memLp, fun v ↦ (h.hasWeakLineDerivOn v).congr_ae_deriv (.of_forall fun t ↦ by
    simp only [inner_sub_left, inner_lerayConvection_toLpL, Pi.zero_apply, map_zero, zero_apply]
    ring)⟩

/-- Along a weak solution of Leray's regularized equations with a continuous representative on
$`[a, b]`, the convective field $`((\rho \star u) \cdot \nabla) u` lies in $`L^2(a, b; L^2)`. -/
theorem memLp_lerayConvection_comp (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    MemLp (fun t ↦ lerayConvection ρ (u t)) 2 (volume.restrict (Ioo a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine MemLp.of_le (h.memLp.norm.const_mul (‖ρ‖ * C))
    ((continuous_lerayConvection ρ).comp_aestronglyMeasurable h.memLp.aestronglyMeasurable) ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t hwt ht
  have hCt := hC t (Ioo_subset_Icc_self ht)
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  calc ‖lerayConvection ρ (u t)‖
      ≤ ‖ρ‖ * ‖toLpL E 2 μ (u t)‖ * ‖weakFDerivL E 2 μ (u t)‖ := norm_lerayConvection_le ρ (u t)
    _ ≤ ‖ρ‖ * C * ‖u t‖ := by
      rw [hwt]
      have := (norm_nonneg _).trans hCt
      gcongr
      exact norm_weakFDerivL_apply_le (u t)

end Stokes

/-! ### Bounds in the plane that do not depend on the kernel -/

section Planar

variable {ν a b : ℝ} {ρ : Lp ℝ 2 (volume : Measure E)} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u : ℝ → SolenoidalW1p E 2 volume}
  {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}

/-- The weak Stokes equation
$`\nu \int \langle \nabla w, \nabla v' \rangle = \langle \mathbb{P} g - D, v' \rangle` identifies
the Laplacian of {lean}`w` as $`\nu^{-1} (D - \mathbb{P} g)`. -/
private theorem mem_graph_of_forall_gradientForm_eq (hν : 0 < ν) {w : SolenoidalW1p E 2 volume}
    {g : Lp E 2 (volume : Measure E)} {D : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (h : ∀ v', ν * gradientForm volume w v' =
      ⟪solenoidalProjection volume g - D, toLpL E 2 volume v'⟫_ℝ) :
    ((toLpL E 2 volume w : Lp E 2 (volume : Measure E)),
      ν⁻¹ • ((D : Lp E 2 (volume : Measure E)) - lerayProjection volume g)) ∈
        (weakLaplacianLp E E 2).graph := by
  have hΔ := mem_graph_weakLaplacianLp_of_forall_gradientForm_eq (u := w)
    (g := ((ν⁻¹ • (D - solenoidalProjection volume g) :
      (solenoidalLp E 2 (volume : Measure E)).toSubmodule) : Lp E 2 (volume : Measure E)))
    fun v' ↦ by
      have key := h v'
      rw [inner_sub_left] at key
      rw [← Submodule.coe_inner, real_inner_smul_left, inner_sub_left]
      field_simp
      linarith
  rwa [lerayProjection_eq_self_iff.2 (ν⁻¹ • (D - solenoidalProjection volume g) :
      (solenoidalLp E 2 (volume : Measure E)).toSubmodule).property, Submodule.coe_smul,
    Submodule.coe_sub, coe_solenoidalProjection] at hΔ

/-- The dissipation $`t \mapsto \|\nabla u(t)\|^2` of a regularized solution is integrable on
$`(a, b)`. -/
private theorem integrable_gradientForm_comp (h : IsLerayRegularizedSolution ν ρ f a b u) :
    Integrable (fun t ↦ gradientForm volume (u t) (u t)) (volume.restrict (Ioo a b)) :=
  MemLp.integrable_apply ((gradientForm volume).comp_memLp' h.memLp) h.memLp

/-- The pointwise $`H^1` energy inequality along a regularized solution in the plane, with
$`\|u(t)\|_2 \le M` from the energy bound and $`\|\nabla u\|_2^2 \le \int \|\nabla u\|^2_{HS}`. -/
private theorem ae_two_mul_inner_add_le (hE : finrank ℝ E = 2) (hν : 0 < ν)
    (hρ : eLpNorm ρ 1 volume ≤ 1) (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {d : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    {v : ℝ → SolenoidalW1p E 2 volume} (huv : u =ᵐ[volume.restrict (Ioo a b)] v)
    (hgraph : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), ν⁻¹ • ((d t : Lp E 2 volume) -
        lerayProjection volume (f t - lerayConvection ρ (u t)))) ∈ (weakLaplacianLp E E 2).graph) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      2 * ⟪solenoidalProjection volume (f t - lerayConvection ρ (u t)) - d t, d t⟫_ℝ +
        ν ^ 2 * ‖ν⁻¹ • ((d t : Lp E 2 volume) -
          lerayProjection volume (f t - lerayConvection ρ (u t)))‖ ^ 2 ≤
      2 * ‖f t‖ ^ 2 + 256 / ν ^ 3 * (‖w a‖ + ∫ s in a..b, ‖f s‖) ^ 2 *
        gradientForm volume (u t) (u t) * (ν * gradientForm volume (v t) (v t)) := by
  filter_upwards [hgraph, huv, hae, ae_restrict_mem measurableSet_Ioo] with t hgt hvt hwt ht
  refine (two_mul_inner_sub_add_le_of_finrank_eq_two hE hν hρ (u t) (f t) (d t) hgt).trans ?_
  have hN : ‖toLpL E 2 volume (u t)‖ ≤ ‖w a‖ + ∫ s in a..b, ‖f s‖ := by
    rw [hwt]
    exact h.norm_le_add_integral_Icc hν.le hf hw hae (Ioo_subset_Icc_self ht)
  have hG := norm_weakFDerivL_sq_le_gradientForm (μ := volume) (u t)
  have h4 : ‖weakFDerivL E 2 volume (u t)‖ ^ 4 ≤ gradientForm volume (u t) (u t) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hG 2
  calc 2 * ‖f t‖ ^ 2 + 256 / ν ^ 2 * ‖toLpL E 2 volume (u t)‖ ^ 2 *
        ‖weakFDerivL E 2 volume (u t)‖ ^ 4
      ≤ 2 * ‖f t‖ ^ 2 + 256 / ν ^ 2 * (‖w a‖ + ∫ s in a..b, ‖f s‖) ^ 2 *
          gradientForm volume (u t) (u t) ^ 2 := by gcongr
    _ = _ := by
      rw [← hvt]
      field_simp

/-- *The integrated $`H^1` energy inequality* along a regularized solution in the plane with an
initial value $`v_0 \in H^1_{\sigma}`. The solution has a representative $`v` continuous in
$`H^1_{\sigma}` and a Laplacian $`L \in L^2(a, b; L^2)`, and
$`\nu \|\nabla v(t)\|^2 + \nu^2 \int_a^t \|L\|^2` is at most
$`\nu \|\nabla v_0\|^2 + 2 \int_a^t \|f\|^2 + \int_a^t \beta (\nu \|\nabla v\|^2)` with
$`\beta = 256 \nu^{-3} M^2 \|\nabla u\|^2`. -/
private theorem energy_le (hE : finrank ℝ E = 2) (hν : 0 < ν) (hρ : eLpNorm ρ 1 volume ≤ 1)
    (h : IsLerayRegularizedSolution ν ρ f a b u) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {v₀ : SolenoidalW1p E 2 volume} (h₀ : w a = toLpL E 2 volume v₀) :
    ∃ (L : ℝ → Lp E 2 (volume : Measure E)) (v : ℝ → SolenoidalW1p E 2 volume),
      MemLp L 2 (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈
          (weakLaplacianLp E E 2).graph) ∧
      ContinuousOn v (Icc a b) ∧ u =ᵐ[volume.restrict (Ioo a b)] v ∧
      ∀ t ∈ Icc a b, ν * gradientForm volume (v t) (v t) + ν ^ 2 * ∫ r in a..t, ‖L r‖ ^ 2 ≤
        ν * gradientForm volume v₀ v₀ + 2 * (∫ r in a..t, ‖f r‖ ^ 2) +
          ∫ r in a..t, 256 / ν ^ 3 * (‖w a‖ + ∫ s in a..b, ‖f s‖) ^ 2 *
            gradientForm volume (u r) (u r) * (ν * gradientForm volume (v r) (v r)) := by
  have hc := h.memLp_lerayConvection_comp hw hae
  obtain ⟨d, v, hd, -, heq, hv, huv, hva, hid, -⟩ :=
    h.isLinearStokesSolution.exists_memLp_hasWeakLineDerivOn hν (hf.sub hc) hw hae h₀
  have hgraph : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), ν⁻¹ • ((d t : Lp E 2 volume) -
        lerayProjection volume (f t - lerayConvection ρ (u t)))) ∈
          (weakLaplacianLp E E 2).graph := by
    filter_upwards [heq] with t ht
    exact mem_graph_of_forall_gradientForm_eq hν ht
  have hP := (solenoidalProjection volume).comp_memLp' (hf.sub hc)
  have hd' : MemLp (fun t ↦ (d t : Lp E 2 (volume : Measure E))) 2 (volume.restrict (Ioo a b)) :=
    (Submodule.subtypeL (solenoidalLp E 2 (volume : Measure E)).toSubmodule).comp_memLp' hd
  have hP' : MemLp (fun t ↦ lerayProjection volume (f t - lerayConvection ρ (u t))) 2
      (volume.restrict (Ioo a b)) :=
    (lerayProjection (volume : Measure E)).comp_memLp' (hf.sub hc)
  have hL : MemLp (fun t ↦ ν⁻¹ • ((d t : Lp E 2 (volume : Measure E)) -
      lerayProjection volume (f t - lerayConvection ρ (u t)))) 2 (volume.restrict (Ioo a b)) :=
    (hd'.sub hP').const_smul ν⁻¹
  refine ⟨fun t ↦ ν⁻¹ • ((d t : Lp E 2 volume) -
    lerayProjection volume (f t - lerayConvection ρ (u t))), v, hL, hgraph, hv, huv,
    fun t ht ↦ ?_⟩
  have hy : ContinuousOn (fun r ↦ ν * gradientForm volume (v r) (v r)) (Icc a b) :=
    continuousOn_const.mul ((gradientForm volume).continuous₂.comp_continuousOn (hv.prodMk hv))
  have hβy := ((((integrableOn_Icc_iff_integrableOn_Ioo).2
    ((integrable_gradientForm_comp h).const_mul (256 / ν ^ 3 * (‖w a‖ + ∫ s in a..b, ‖f s‖) ^ 2))
    ).mul_continuousOn hy isCompact_Icc).mono_set Ioo_subset_Icc_self)
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  have h1 : IntervalIntegrable (fun r ↦ ⟪solenoidalProjection volume
      (f r - lerayConvection ρ (u r)) - d r, d r⟫_ℝ) volume a t :=
    intervalIntegrable_of_integrable_restrict_Ioo ((hP.sub hd).integrable_inner hd) ha ht
  have h2 : IntervalIntegrable (fun r ↦ ‖ν⁻¹ • ((d r : Lp E 2 (volume : Measure E)) -
      lerayProjection volume (f r - lerayConvection ρ (u r)))‖ ^ 2) volume a t :=
    intervalIntegrable_of_integrable_restrict_Ioo hL.norm.integrable_sq ha ht
  have h3 := intervalIntegrable_of_integrable_restrict_Ioo hf.norm.integrable_sq ha ht
  have h4 := intervalIntegrable_of_integrable_restrict_Ioo hβy ha ht
  have hint := intervalIntegral.integral_mono_ae_restrict ht.1
    ((h1.const_mul 2).add (h2.const_mul (ν ^ 2))) ((h3.const_mul 2).add h4)
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2)
      (by rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
          exact ae_two_mul_inner_add_le hE hν hρ h hf hw hae huv hgraph))
  rw [intervalIntegral.integral_add (h1.const_mul 2) (h2.const_mul _),
    intervalIntegral.integral_add (h3.const_mul 2) h4, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  have hid' := hid a (left_mem_Icc.2 (ht.1.trans ht.2)) t ht
  rw [hva] at hid'
  beta_reduce
  linarith

/-- The dissipation of a regularized solution on $`(a, b)` is at most $`M^2 / (2\nu)`. -/
private theorem integral_gradientForm_le (hν : 0 < ν) (hab : a ≤ b)
    (h : IsLerayRegularizedSolution ν ρ f a b u) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    ∫ r in a..b, gradientForm volume (u r) (u r) ≤
      (‖w a‖ + ∫ s in a..b, ‖f s‖) ^ 2 / (2 * ν) := by
  have h' := h.norm_sq_add_two_mul_integral_le_sq hν.le hf hw hae (right_mem_Icc.2 hab)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖w b‖]

/-- The coefficient $`\beta = 256 \nu^{-3} M^2 \|\nabla u\|^2` of the $`H^1` energy inequality is
integrable on $`[a, b]`, with $`\int_a^b \beta \le 128 M^4 / \nu^4`, where
$`M = \|w(a)\| + \int_a^b \|f\|`. -/
private theorem integrableOn_coeff_and_integral_le (hν : 0 < ν) (hab : a ≤ b)
    (h : IsLerayRegularizedSolution ν ρ f a b u) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {M : ℝ}
    (hM : M = ‖w a‖ + ∫ s in a..b, ‖f s‖) :
    IntegrableOn (fun r ↦ 256 / ν ^ 3 * M ^ 2 * gradientForm volume (u r) (u r)) (Icc a b) ∧
      ∫ r in a..b, 256 / ν ^ 3 * M ^ 2 * gradientForm volume (u r) (u r) ≤
        128 * M ^ 4 / ν ^ 4 := by
  refine ⟨(integrableOn_Icc_iff_integrableOn_Ioo).2
    ((integrable_gradientForm_comp h).const_mul _), ?_⟩
  have hG := integral_gradientForm_le hν hab h hf hw hae
  rw [← hM] at hG
  rw [intervalIntegral.integral_const_mul]
  calc _ ≤ 256 / ν ^ 3 * M ^ 2 * (M ^ 2 / (2 * ν)) := by gcongr
    _ = _ := by field_simp; ring

/-- *Bounds in the plane that do not depend on the kernel.* In dimension two, let $`\nu > 0`,
$`a \le b`, $`f \in L^2(a, b; L^2)` and $`v_0 \in H^1_{\sigma}(E)`. There is a constant $`K` such
that every weak solution $`u` of Leray's regularized equations on $`(a, b)` with a kernel
$`\|\rho\|_1 \le 1` and a continuous representative with initial value {lean}`v₀` satisfies
$`\|\nabla u(t)\|^2 \le K` for almost every $`t`, and has a Laplacian $`\Delta u \in L^2(a, b; L^2)`
with $`\int_a^b \|\Delta u\|^2 \le K`. Here $`\|\nabla u\|^2` is
{name}`TauCeti.SolenoidalW1p.gradientForm` on the diagonal. -/
theorem exists_bound_of_finrank_eq_two (hE : finrank ℝ E = 2) (hν : 0 < ν) (hab : a ≤ b)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (v₀ : SolenoidalW1p E 2 volume) :
    ∃ K : ℝ, ∀ (ρ : Lp ℝ 2 (volume : Measure E)) (u : ℝ → SolenoidalW1p E 2 volume)
      (w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule), eLpNorm ρ 1 volume ≤ 1 →
      IsLerayRegularizedSolution ν ρ f a b u → ContinuousOn w (Icc a b) →
      (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w →
      w a = toLpL E 2 volume v₀ →
      (∀ᵐ t ∂volume.restrict (Ioo a b), gradientForm volume (u t) (u t) ≤ K) ∧
      ∃ L : ℝ → Lp E 2 (volume : Measure E), MemLp L 2 (volume.restrict (Ioo a b)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈
            (weakLaplacianLp E E 2).graph) ∧
        ∫ t in Ioo a b, ‖L t‖ ^ 2 ≤ K := by
  set M := ‖toLpL E 2 volume v₀‖ + ∫ s in a..b, ‖f s‖ with hM
  set α := ν * gradientForm volume v₀ v₀ + 2 * ∫ s in a..b, ‖f s‖ ^ 2 with hα
  set B := 128 * M ^ 4 / ν ^ 4 with hB
  have hα₀ : 0 ≤ α := add_nonneg (mul_nonneg hν.le (gradientForm_self_nonneg v₀))
    (mul_nonneg zero_le_two (intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity))
  have hB₀ : 0 ≤ B := by rw [hB]; positivity
  have hY₀ : 0 ≤ α * Real.exp B := mul_nonneg hα₀ (Real.exp_pos _).le
  refine ⟨α * Real.exp B / ν + (α + α * Real.exp B * B) / ν ^ 2,
    fun ρ u w hρ h hw hae h₀ ↦ ?_⟩
  obtain ⟨L, v, hL, hgraph, hv, huv, hen⟩ := h.energy_le hE hν hρ hf hw hae h₀
  rw [h₀, ← hM] at hen
  -- Grönwall's inequality bounds `y = ν ‖∇v‖²` by `α e^B` on `[a, b]`.
  obtain ⟨hβ, hβB⟩ := integrableOn_coeff_and_integral_le hν hab h hf hw hae (by rw [h₀])
  rw [← hB] at hβB
  have hβ₀ (r : ℝ) : 0 ≤ 256 / ν ^ 3 * M ^ 2 * gradientForm volume (u r) (u r) :=
    mul_nonneg (by positivity) (gradientForm_self_nonneg _)
  have hy : ContinuousOn (fun r ↦ ν * gradientForm volume (v r) (v r)) (Icc a b) :=
    continuousOn_const.mul ((gradientForm volume).continuous₂.comp_continuousOn (hv.prodMk hv))
  have hβy := hβ.mul_continuousOn hy isCompact_Icc
  have hle (s : ℝ) (hs : s ∈ Icc a b) : ν * gradientForm volume (v s) (v s) ≤
      α + ∫ r in a..s, 256 / ν ^ 3 * M ^ 2 * gradientForm volume (u r) (u r) *
        (ν * gradientForm volume (v r) (v r)) := by
    have h1 := hen s hs
    have h2 : ∫ r in a..s, ‖f r‖ ^ 2 ≤ ∫ r in a..b, ‖f r‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (.of_forall fun _ ↦ by positivity)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hf.norm.integrable_sq)
    linarith [hα, mul_nonneg (sq_nonneg ν)
      (intervalIntegral.integral_nonneg (μ := volume) hs.1 fun r _ ↦ sq_nonneg ‖L r‖)]
  have hY (t : ℝ) (ht : t ∈ Icc a b) : ν * gradientForm volume (v t) (v t) ≤ α * Real.exp B :=
    le_mul_exp_of_le_add_integral_mul (u := fun r ↦ ν * gradientForm volume (v r) (v r)) hβ
      (.of_forall hβ₀) hβy (ae_restrict_of_forall_mem measurableSet_Icc hle) hα₀ hβB ht (hle t ht)
  refine ⟨?_, L, hL, hgraph, ?_⟩
  · filter_upwards [huv, ae_restrict_mem measurableSet_Ioo] with t hut ht
    rw [hut]
    have h2 : gradientForm volume (v t) (v t) ≤ α * Real.exp B / ν := by
      rw [le_div_iff₀ hν]
      linarith [hY t (Ioo_subset_Icc_self ht)]
    linarith [div_nonneg (add_nonneg hα₀ (mul_nonneg hY₀ hB₀)) (sq_nonneg ν)]
  -- `ν² ∫ ‖L‖² ≤ α + ∫ β y ≤ α + α e^B B`.
  have hβyB := TauCeti.intervalIntegral.integral_mul_le_mul_of_le_of_integral_le hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hβ)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hβy) (fun r _ ↦ hβ₀ r) hβB hY₀ hY
  have h1 := hen b (right_mem_Icc.2 hab)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have h2 : ∫ r in a..b, ‖L r‖ ^ 2 ≤ (α + α * Real.exp B * B) / ν ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hα, mul_nonneg hν.le (gradientForm_self_nonneg (v b))]
  linarith [div_nonneg hY₀ hν.le]

end Planar

end IsLerayRegularizedSolution

end TauCeti
