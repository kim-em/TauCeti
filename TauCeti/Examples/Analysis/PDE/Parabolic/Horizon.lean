/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.HeatEquation
import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.LowOrder
import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.SpaceIndependent
import scripts.DocRoles

set_option doc.verso true

/-!
# How the constants of the whole-space parabolic theory depend on the horizon

On the slab $`[0, T] \times \mathbb{R}^n` let
$`P u = \partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u`. The classical
whole-space theory gives two estimates whose constants depend on the horizon $`T`. This file shows,
with two explicit solutions, that this dependence is necessary.

* *The comparison bound.* Let $`a` be positive semidefinite with trace at most
  $`\Lambda (1 + \|x\|^2)`, let $`\|b\| \le \beta (1 + \|x\|)`, and let $`c \le \gamma` with
  $`0 \le \gamma`. Then a bounded classical solution of $`P u \le F` with $`u(\cdot, 0) \le M`,
  where $`0 \le M` and $`0 \le F`, satisfies $`u \le \exp(\gamma(t), M + t(F))`
  ({name}`TauCeti.PDE.le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add`).
  The function $`u = M \exp(\gamma t)` solves $`\partial_t u - \Delta u - \gamma u = 0` with
  $`u(\cdot, 0) = M`, and for $`0 \le \gamma` it attains the bound $`M \exp(\gamma t)`. So the
  exponent $`\gamma = \sup c` cannot be lowered: for every $`\gamma' < \gamma` the bound
  $`\exp (\gamma' T) M` fails at time $`T`
  ({forward (full := TauCeti.Examples.ParabolicHorizon.exists_exp_mul_mul_lt_of_lt)}`exists_exp_mul_mul_lt_of_lt`).
  For $`\gamma = 1` this is the solution $`u = e^t` of $`\partial_t u - \Delta u - u = 0`.
* *The Schauder estimate.* Let $`0 < \alpha < 1`, and let $`P` be uniformly elliptic with bounded
  $`\alpha`-Hölder coefficients. In the bounded parabolic Hölder space $`C_b^{2+\alpha,1+\alpha/2}`
  on $`[0, T] \times \mathbb{R}^n`, every $`u` satisfies
  $`\|u\| \le K (\|P u\|_{\alpha,\mathrm{par}} + \|u(\cdot, 0)\|_{2,\alpha})`. The constant $`K`
  depends on $`\alpha`, the ellipticity constants, the bound on the coefficients and a bound $`T_0`
  on the horizon, and is uniform over the horizons $`T \le T_0`
  ({name (scope := "TauCeti.Analysis.PDE.Parabolic.Holder.Schauder")}`TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL`).
  The map $`u = t` has $`P u = 1` for every operator without zeroth-order term, and vanishes at
  $`t = 0`, while its supremum is $`T`. So every such constant satisfies $`K \ge T`
  ({forward (full := TauCeti.Examples.ParabolicHorizon.le_of_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTraceL)}`le_of_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTraceL`).
  In particular the solution operator of the heat equation on $`[0, T] \times \mathbb{R}^n` has norm
  at least $`T`
  ({forward (full := TauCeti.Examples.ParabolicHorizon.le_norm_heatSolutionL)}`le_norm_heatSolutionL`),
  and no single constant serves every horizon
  ({forward (full := TauCeti.Examples.ParabolicHorizon.not_exists_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTraceL)}`not_exists_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTraceL`).

## Main declarations

All declarations are in the namespace TauCeti.Examples.ParabolicHorizon.

* {forward (full := TauCeti.Examples.ParabolicHorizon.exists_exp_mul_mul_lt_of_lt)}`exists_exp_mul_mul_lt_of_lt`:
  the exponent of the comparison bound cannot be lowered.
* {forward (full := TauCeti.Examples.ParabolicHorizon.le_of_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTraceL)}`le_of_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTraceL`:
  a Schauder constant on $`[0, T] \times \mathbb{R}^n` is at least $`T`.
* {forward (full := TauCeti.Examples.ParabolicHorizon.le_norm_heatSolutionL)}`le_norm_heatSolutionL`:
  the heat solution operator on $`[0, T] \times \mathbb{R}^n` has norm at least $`T`.
* {forward (full := TauCeti.Examples.ParabolicHorizon.not_exists_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTraceL)}`not_exists_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTraceL`:
  no Schauder constant for the heat equation is uniform in the horizon.

## References

* A. Lunardi, _Linear and nonlinear diffusion problems_, Cortona lecture notes, 2004,
  Corollary 4.2.10 (the Schauder estimate on a finite time slab).
* G. M. Lieberman, _Second Order Parabolic Differential Equations_, World Scientific, 1996,
  Chapter 2 (the comparison principle with the factor $`\exp(\gamma(t))`).
-/

public section

noncomputable section

namespace TauCeti.Examples.ParabolicHorizon

open Set ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal

variable {ι : Type*} [Fintype ι]

/-! ### The comparison bound -/

variable [DecidableEq ι] in
/-- *The exponent of the comparison bound is sharp.* Let $`\gamma' < \gamma`, $`M > 0` and $`T > 0`,
and let {lean}`a`, {lean}`b` be any coefficient fields. The function $`u(t, x) = M \exp(\gamma t)`
is a bounded classical solution of

$`\partial_t u = a^{ij} \partial_i \partial_j u + b^i \partial_i u + \gamma u`, $`u(\cdot, 0) = M`,

but $`u(T, x) > \exp (\gamma' T) M`. When $`0 \le \gamma` and {lean}`a`, {lean}`b` satisfy the
growth conditions of the comparison bound
{name}`TauCeti.PDE.le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add`,
for instance $`a = 1` and $`b = 0`, $`u` satisfies all its hypotheses with $`c \equiv \gamma` and
$`F = 0`, and the bound $`u \le \exp(\gamma(t), M)` that it gives is an equality. -/
theorem exists_exp_mul_mul_lt_of_lt (a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {T M γ γ' : ℝ} (hT : 0 < T) (hM : 0 < M)
    (hγ : γ' < γ) :
    ∃ u : ℝ → EuclideanSpace ℝ ι → ℝ,
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
      BddAbove (Function.uncurry u '' Icc 0 T ×ˢ univ) ∧
      (∀ t x, ContDiffAt ℝ 2 (u t) x) ∧
      (∀ t x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ t x, deriv (fun s ↦ u s x) t =
        ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + γ * u t x) ∧
      (∀ x, u 0 x = M) ∧
      ∀ x, Real.exp (γ' * T) * M < u T x := by
  refine ⟨fun t _ ↦ M * Real.exp (γ * t), ?_, ?_, fun _ _ ↦ contDiffAt_const,
    fun _ _ ↦ by fun_prop, fun t x ↦ ?_, fun _ ↦ by simp, fun _ ↦ ?_⟩
  · exact (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦
      M * Real.exp (γ * p.1)).continuousOn
  · -- On `[0, T]` the exponent `γ t` is at most `|γ| T`.
    refine ⟨M * Real.exp (|γ| * T), ?_⟩
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [le_abs_self γ, abs_nonneg γ, ht.1, ht.2])) hM.le
  · -- The solution is constant in space, so only the time derivative and `γ u` remain.
    have hd : HasDerivAt (fun s ↦ M * Real.exp (γ * s)) (M * (Real.exp (γ * t) * (γ * 1))) t :=
      (((hasDerivAt_id t).const_mul γ).exp).const_mul M
    simp [hd.deriv]
    ring
  · rw [mul_comm]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hγ hT)) hM

/-! ### The Schauder estimate -/

variable {α T : ℝ≥0} {hT : (0 : ℝ) < T}

variable [DecidableEq ι] in
/-- *A Schauder constant on $`[0, T] \times \mathbb{R}^n` is at least {lean}`T`.* Let
$`P u = \partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u` have no zeroth-order term.
If $`\|u\| \le C (\|P u\|_{\alpha,\mathrm{par}} + \|u(\cdot, 0)\|_{2,\alpha})` for every
$`u \in C_b^{2+\alpha,1+\alpha/2}` on $`[0, T] \times \mathbb{R}^n`, then $`T \le C`: the map
$`u = t` has $`P u = 1`, vanishes at $`t = 0` and has supremum {lean}`T`. No ellipticity of
{lean}`a` is used. -/
theorem le_of_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTraceL
    (hα : α ≤ 1) (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) {C : ℝ}
    (hC : ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT,
      ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα a b 0 u‖ +
        ‖spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ u‖)) :
    (T : ℝ) ≤ C := by
  -- The map `u = t`, built from main's map of time alone.
  set u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT :=
    ParabolicCkHolderSpace.equivParabolicC2HolderSpace
      (ParabolicCkHolderSpace.compSlabTime (k := 2) hα (g := id) contDiff_id)
  have hu : ∀ p, u p = (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time := fun p ↦ by
    simp [u]
  -- `u` is constant in space, and its time derivative is `1`.
  have hx : ∀ p, spatialFDerivL u p = 0 := fun p ↦ by simp [u]
  have hxx : ∀ p, spatialSecondFDerivL u p = 0 := fun p ↦ by
    simp [u, LinearIsometryEquiv.map_zero]
  have ht : ∀ p, timeDerivL u p = 1 := fun p ↦ by simp [u]
  have hP : euclideanParabolicOperatorL hα a b 0 u = HolderSpace.const 1 :=
    HolderSpace.ext fun p ↦ by
      obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
      simp [hx, hxx, ht, HolderSpace.zero_apply]
  have h0 : spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ u = 0 :=
    CkHolderSpace.ext fun x ↦ by simp [spatialTraceL_apply, hu, time_slabMk]
  -- The supremum of `u` is at least its value `T` at time `T`.
  have hTu : (T : ℝ) ≤ ‖u‖ := by
    have h := (valueL u).norm_coe_le_norm (slabMk 0 ⟨T, right_mem_Icc.2 hT.le⟩)
    rw [valueL_apply, hu, time_slabMk, Real.norm_of_nonneg T.coe_nonneg] at h
    exact h.trans (norm_valueL_le u)
  have hle := hTu.trans (hC u)
  rw [hP, h0, norm_zero, add_zero] at hle
  have h1 : ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ ι) 0 T) (1 : ℝ)‖ ≤ 1 :=
    (HolderSpace.norm_const_le _).trans_eq norm_one
  -- Since `T > 0`, the constant `C` is positive, and `‖P u‖ ≤ 1` gives `T ≤ C`.
  rcases le_or_gt 0 C with hC0 | hC0
  · exact hle.trans (mul_le_of_le_one_right hC0 h1)
  · nlinarith [norm_nonneg (HolderSpace.const (α := α)
      (X := slab (E := EuclideanSpace ℝ ι) 0 T) (1 : ℝ))]

/-- *The heat solution operator on $`[0, T] \times \mathbb{R}^n` has norm at least {lean}`T`.* The
solution operator $`(f, g) \mapsto u` of $`\partial_t u - \Delta u = f`, $`u(\cdot, 0) = g`, from
$`C_b^{\alpha,\alpha/2} \times C_b^{2,\alpha}` to $`C_b^{2+\alpha,1+\alpha/2}`, maps $`(1, 0)` to
$`u = t`, whose supremum is {lean}`T`. -/
theorem le_norm_heatSolutionL (hα₀ : 0 < α) (hα₁ : α < 1) :
    (T : ℝ) ≤ ‖heatSolutionL (E := EuclideanSpace ℝ ι) (F := ℝ) hα₀ hα₁ hT‖ := by
  classical
  refine le_of_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTraceL
    (hT := hT) hα₁.le
    (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 fun u ↦ ?_
  -- `u` is the heat solution of its own data, whose norm is at most the sum of the two parts.
  set S := heatSolutionL (E := EuclideanSpace ℝ ι) (F := ℝ) hα₀ hα₁ hT
  set L := heatInitialDataL (E := EuclideanSpace ℝ ι) (F := ℝ) hα₁.le hT
  have hL : ‖L u‖ ≤ ‖(L u).1‖ + ‖(L u).2‖ := by
    rw [Prod.norm_def]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  have h := S.le_opNorm (L u)
  rw [heatSolutionL_heatInitialDataL] at h
  refine h.trans ?_
  rw [← heatInitialDataL_fst_eq_euclideanParabolicOperatorL, ← heatInitialDataL_snd hα₁.le]
  gcongr

variable [DecidableEq ι] in
/-- *No Schauder constant for the heat equation is uniform in the horizon.* There is no $`C` such
that $`\|u\| \le C (\|\partial_t u - \Delta u\|_{\alpha,\mathrm{par}} + \|u(\cdot, 0)\|_{2,\alpha})`
for every $`u \in C_b^{2+\alpha,1+\alpha/2}` on $`[0, T] \times \mathbb{R}^n` and every $`T > 0`.
The Schauder estimate
{name (scope := "TauCeti.Analysis.PDE.Parabolic.Holder.Schauder")}`TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL`
is uniform only over bounded horizons $`T \le T_0`. -/
theorem not_exists_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTraceL
    (hα : α ≤ 1) :
    ¬ ∃ C : ℝ, ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T)
      (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT),
      ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα
          (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0 u‖ +
        ‖spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ u‖) := by
  rintro ⟨C, hC⟩
  -- The horizon `T = |C| + 1` exceeds `C`.
  obtain ⟨T, hTC⟩ : ∃ T : ℝ≥0, (T : ℝ) = |C| + 1 := ⟨⟨|C| + 1, by positivity⟩, rfl⟩
  have hT : (0 : ℝ) < T := by
    rw [hTC]
    positivity
  have h := le_of_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTraceL hα
    _ _ (hC T hT)
  linarith [le_abs_self C]

end TauCeti.Examples.ParabolicHorizon
