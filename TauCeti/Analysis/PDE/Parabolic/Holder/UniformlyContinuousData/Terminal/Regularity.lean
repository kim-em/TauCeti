/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.UniformlyContinuousData
import scripts.DocRoles

set_option doc.verso true

/-!
# Terminal-value problems with uniformly continuous data before the terminal time

On $`\mathbb{R}^n = ` {name}`EuclideanSpace` $`\mathbb{R}\ \iota` and a time slab
$`Q = \mathbb{R}^n \times [0, T]`, let

$`P_{\mathrm{back}} u = \partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u`

have coefficients in $`C_b^{\alpha,\alpha/2}(Q)`, $`0 < \alpha < 1`, with $`a` uniformly elliptic.
For a forcing $`f \in C_b^{\alpha,\alpha/2}(Q)` and a terminal datum $`g` that is only bounded and
uniformly continuous, the terminal-value problem $`P_{\mathrm{back}} u = f`, $`u(\cdot, T) = g` is
solved by the extended solution operator
{name}`TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUC`, a continuous linear map into
the bounded continuous functions on $`Q`. This file shows that before the terminal time this
solution is a classical one, with the Schauder estimate weighted by the distance to the terminal
time.

For $`0 < \delta < T`, the solution restricted to $`\mathbb{R}^n \times [0, T - \delta]` is given by
a continuous linear map
{forward (full := TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUCRestrictL)}`euclideanTerminalSolutionBUCRestrictL`
from $`C_b^{\alpha,\alpha/2}(Q) \times \operatorname{BUC}(\mathbb{R}^n)` to
$`C_b^{2+\alpha,1+\alpha/2}(\mathbb{R}^n \times [0, T - \delta])`, whose values are those of
{name}`TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUC`
({forward (full := TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUCRestrictL_apply)}`euclideanTerminalSolutionBUCRestrictL_apply`),
which solves $`P_{\mathrm{back}} u = f` there
({forward (full := TauCeti.ParabolicC2HolderSpace.euclideanBackwardParabolicOperatorL_euclideanTerminalSolutionBUCRestrictL)}`euclideanBackwardParabolicOperatorL_euclideanTerminalSolutionBUCRestrictL`),
and which satisfies

$`\delta^{1 + \alpha/2} \|u\|_{2+\alpha,\mathrm{par};[0,T-\delta]} \le C \max(\|f\|_{\alpha,\mathrm{par}}, \sup |g|)`

uniformly in $`0 < \delta < T`, in the coefficients with given ellipticity and Hölder bounds, and in
horizons $`T \le T_0`
({forward (full := TauCeti.ParabolicC2HolderSpace.exists_rpow_mul_norm_euclideanTerminalSolutionBUCRestrictL_le)}`exists_rpow_mul_norm_euclideanTerminalSolutionBUCRestrictL_le`).
These are the time reversals of the corresponding statements for the Cauchy problem at positive
times ({name}`TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUCRestrictL`).

## The argument

Time reversal $`R(x, s) = (x, T - s)` turns $`P_{\mathrm{back}}` into a forward operator with the
reversed coefficients
({name}`TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL_timeReverseLIE`), the
terminal-value problem into a Cauchy problem, and $`\mathbb{R}^n \times [0, T - \delta]` into
$`\mathbb{R}^n \times [\delta, T]`; this is how
{name}`TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUC` is built from
{name}`TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUC`. So
{forward (full := TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUCRestrictL)}`euclideanTerminalSolutionBUCRestrictL`
is the time reversal of {name}`TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUCRestrictL`
with the reversed coefficients and data, and its properties are those of the forward operator. The
weighted estimate keeps its constant because time reversal is an isometry and does not increase the
norm of the data.

## Main declarations

All declarations are in the {name}`TauCeti.ParabolicC2HolderSpace` namespace.

* {forward (full := TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUCRestrictL)}`euclideanTerminalSolutionBUCRestrictL`:
  the solution on $`\mathbb{R}^n \times [0, T - \delta]` as a $`C_b^{2+\alpha,1+\alpha/2}` map.
* {forward (full := TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUCRestrictL_toBUC)}`euclideanTerminalSolutionBUCRestrictL_toBUC`:
  on $`C_b^{2,\alpha}` terminal data it is the restricted classical solution.
* {forward (full := TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUCRestrictL_apply)}`euclideanTerminalSolutionBUCRestrictL_apply`:
  it is the extended solution.
* {forward (full := TauCeti.ParabolicC2HolderSpace.euclideanBackwardParabolicOperatorL_euclideanTerminalSolutionBUCRestrictL)}`euclideanBackwardParabolicOperatorL_euclideanTerminalSolutionBUCRestrictL`:
  it solves the backward equation.
* {forward (full := TauCeti.ParabolicC2HolderSpace.exists_rpow_mul_norm_euclideanTerminalSolutionBUCRestrictL_le)}`exists_rpow_mul_norm_euclideanTerminalSolutionBUCRestrictL_le`:
  the Schauder estimate before the terminal time for bounded uniformly continuous terminal data.

## References

* A. Lunardi, _Linear and nonlinear diffusion problems_, Cortona lecture notes, 2004, Chapter 4
  (solutions with continuous data as limits of solutions with smooth data).
* A. Friedman, _Partial Differential Equations of Parabolic Type_, Chapter 2, Section 4 (backward
  equations and time reversal).
-/

public section
noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Set ParabolicSpaceTime BoundedContinuousFunction
open CkHolderSpace (toBUC)
open HolderSpace (slabTimeReverseLIE)
open scoped NNReal

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
  (hT : (0 : ℝ) < T) (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
  (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
  (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
  (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
    lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
  {δ : ℝ} (hδ : 0 < δ) (hδT : δ < T)

/-- *The terminal-value solution before the terminal time.* For $`0 < \delta < T`, the restriction
to $`\mathbb{R}^n \times [0, T - \delta]` of the solution of the terminal-value problem
$`P_{\mathrm{back}} u = f`, $`u(\cdot, T) = g` with bounded uniformly continuous terminal datum
$`g`, as a continuous $`\mathbb{R}`-linear map
$`C_b^{\alpha,\alpha/2}(\mathbb{R}^n \times [0, T]) \times \mathrm{BUC}(\mathbb{R}^n) \to
C_b^{2+\alpha,1+\alpha/2}(\mathbb{R}^n \times [0, T - \delta])`. It is the time reversal
$`R(x, s) = (x, T - s)` of {name}`euclideanCauchySolutionBUCRestrictL` with the coefficients
$`a^{ij} \circ R`, $`b^i \circ R`, $`c \circ R` and data $`(-f \circ R, g)`. Its values are those of
{name}`euclideanTerminalSolutionBUC` ({forward}`euclideanTerminalSolutionBUCRestrictL_apply`), so
the extended solution is a classical solution before the terminal time
({forward}`euclideanBackwardParabolicOperatorL_euclideanTerminalSolutionBUCRestrictL`). -/
def euclideanTerminalSolutionBUCRestrictL :
    HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ →L[ℝ]
        ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ (sub_pos.2 hδT) :=
  (timeReverseLIE (E := EuclideanSpace ℝ ι) (F := ℝ) (α := α) (hab := hδT) (T : ℝ)
      (sub_self (T : ℝ)).symm rfl).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((euclideanCauchySolutionBUCRestrictL hα₀ hα₁ hT
      (fun i j ↦ slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (a i j))
      (fun i ↦ slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (b i))
      (slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm c)
      (ellipticity_slabTimeReverseLIE ha) hδ hδT).comp terminalDataTimeReverseL)

variable {a b c}

/-- *The extended solution is $`C^{2+\alpha,1+\alpha/2}` before the terminal time.* On
$`\mathbb{R}^n \times [0, T - \delta]`, the values of {name}`euclideanTerminalSolutionBUCRestrictL`
are those of the extended solution {name}`euclideanTerminalSolutionBUC`. -/
@[simp]
theorem euclideanTerminalSolutionBUCRestrictL_apply
    (d : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ)
    (p : slab (E := EuclideanSpace ℝ ι) 0 (T - δ)) :
    euclideanTerminalSolutionBUCRestrictL hα₀ hα₁ hT a b c ha hδ hδT d p =
      euclideanTerminalSolutionBUC hα₀ hα₁ hT a b c ha d
        (inclusion (slab_subset_slab le_rfl (sub_le_self (T : ℝ) hδ.le)) p) := by
  obtain ⟨f, w⟩ := d
  rw [euclideanTerminalSolutionBUC_apply]
  simp only [euclideanTerminalSolutionBUCRestrictL, ContinuousLinearMap.comp_apply,
    terminalDataTimeReverseL_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, timeReverseLIE_apply, euclideanCauchySolutionBUCRestrictL_apply]
  congr 1
  ext <;> simp

/-- *Agreement with the classical solution.* On a bounded $`C^{2,\alpha}` terminal datum {lean}`g`,
the solution before the terminal time is the restriction to $`\mathbb{R}^n \times [0, T - \delta]`
of the solution in $`C_b^{2+\alpha,1+\alpha/2}(\mathbb{R}^n \times [0, T])` of
$`P_{\mathrm{back}} u = f`, $`u(\cdot, T) = g`. -/
@[simp]
theorem euclideanTerminalSolutionBUCRestrictL_toBUC
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    euclideanTerminalSolutionBUCRestrictL hα₀ hα₁ hT a b c ha hδ hδT (f, toBUC g) =
      restrictL le_rfl (sub_le_self (T : ℝ) hδ.le) (sub_pos.2 hδT)
        ((euclideanTerminalDataCLE hα₀ hα₁ hT a b c ha).symm (f, g)) := by
  ext p
  rw [euclideanTerminalSolutionBUCRestrictL_apply, euclideanTerminalSolutionBUC_toBUC,
    restrictL_apply, valueL_apply]

/-- *The extended solution is a classical solution before the terminal time.* On
$`\mathbb{R}^n \times [0, T - \delta]`, {name}`euclideanTerminalSolutionBUCRestrictL` solves
$`P_{\mathrm{back}} u = f`, where $`P_{\mathrm{back}}` has the coefficients $`a^{ij}`, $`b^i`,
{lean}`c` restricted to $`\mathbb{R}^n \times [0, T - \delta]`. -/
theorem euclideanBackwardParabolicOperatorL_euclideanTerminalSolutionBUCRestrictL
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (w : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) :
    euclideanBackwardParabolicOperatorL hα₁.le
        (fun i j ↦ HolderSpace.compLipschitzL _
          (LipschitzWith.inclusion (slab_subset_slab le_rfl (sub_le_self (T : ℝ) hδ.le))) (a i j))
        (fun i ↦ HolderSpace.compLipschitzL _
          (LipschitzWith.inclusion (slab_subset_slab le_rfl (sub_le_self (T : ℝ) hδ.le))) (b i))
        (HolderSpace.compLipschitzL _
          (LipschitzWith.inclusion (slab_subset_slab le_rfl (sub_le_self (T : ℝ) hδ.le))) c)
        (euclideanTerminalSolutionBUCRestrictL hα₀ hα₁ hT a b c ha hδ hδT (f, w)) =
      HolderSpace.compLipschitzL _
        (LipschitzWith.inclusion (slab_subset_slab le_rfl (sub_le_self (T : ℝ) hδ.le))) f := by
  set S := slabTimeReverse (E := EuclideanSpace ℝ ι) (T : ℝ) (sub_self (T : ℝ)).symm
    (rfl : (T : ℝ) - δ = T - δ)
  ext p
  -- The forward equation of the reversed problem at `S p` is the backward equation at `p`.
  have h := congrArg (fun g ↦ g (S p))
    (euclideanParabolicOperatorL_euclideanCauchySolutionBUCRestrictL hα₀ hα₁ hT
      (b := fun i ↦ slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (b i))
      (c := slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm c)
      (ellipticity_slabTimeReverseLIE ha) hδ hδT
      (-slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm f) w)
  have hp : slabTimeReverse (T : ℝ) (sub_self _).symm (sub_zero _).symm
      (inclusion (slab_subset_slab hδ.le le_rfl) (S p)) =
      inclusion (slab_subset_slab le_rfl (sub_le_self (T : ℝ) hδ.le)) p := by
    ext <;> simp [S]
  simp only [euclideanParabolicOperatorL_apply, HolderSpace.compLipschitzL_apply,
    HolderSpace.neg_apply, HolderSpace.slabTimeReverseLIE_apply, hp] at h
  simp only [euclideanTerminalSolutionBUCRestrictL, euclideanBackwardParabolicOperatorL_apply,
    ContinuousLinearMap.comp_apply, terminalDataTimeReverseL_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    timeReverseLIE_apply, timeDerivL_timeReverseLIE, spatialFDerivL_timeReverseLIE,
    spatialSecondFDerivL_timeReverseLIE, HolderSpace.compLipschitzL_apply]
  simp only [S] at h
  linarith

/-- *Schauder estimate before the terminal time for bounded uniformly continuous data.* For
$`0 < \alpha < 1`, an ellipticity constant $`\lambda > 0`, a bound {lean}`K` on the Hölder norms of
the coefficients and a bound {lean}`T₀` on the horizon, there is a constant {name}`C` such that the
extended solution $`u` of $`P_{\mathrm{back}} u = f`, $`u(\cdot, T) = g` on
$`\mathbb{R}^n \times [0, T]`, $`T \le T_0`, satisfies for every $`0 < \delta < T`

$`\delta^{1 + \alpha/2} \|u\|_{2+\alpha,\mathrm{par};[0,T-\delta]} \le C \max(\|f\|_{\alpha,\mathrm{par}}, \|g\|_\infty)`,

where $`\|u\|_{2+\alpha,\mathrm{par};[0,T-\delta]}` is the $`C_b^{2+\alpha,1+\alpha/2}` norm of $`u`
on $`\mathbb{R}^n \times [0, T - \delta]`. -/
theorem exists_rpow_mul_norm_euclideanTerminalSolutionBUCRestrictL_le {lam : ℝ} (hlam : 0 < lam)
    (K T₀ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T), T ≤ T₀ →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (ha : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ),
        (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
        ∀ {δ : ℝ} (hδ : 0 < δ) (hδT : δ < T)
          (d : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ×
            uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ),
          δ ^ (1 + (α : ℝ) / 2) *
              ‖euclideanTerminalSolutionBUCRestrictL hα₀ hα₁ hT a b c ⟨lam, hlam, ha⟩ hδ hδT d‖ ≤
            C * ‖d‖ := by
  obtain ⟨C, hC, hest⟩ :=
    exists_rpow_mul_norm_euclideanCauchySolutionBUCRestrictL_le (ι := ι) hα₀ hα₁ hlam K T₀
  refine ⟨C, hC, fun T hT hTT₀ a b c ha hak hbk hck δ hδ hδT d ↦ ?_⟩
  -- The forward estimate for the reversed coefficients and data; reversing the coefficients, the
  -- data and the solution keeps their norms.
  have h := hest T hT hTT₀
    (fun i j ↦ slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (a i j))
    (fun i ↦ slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (b i))
    (slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm c)
    (fun p ξ ↦ by
      simpa only [HolderSpace.slabTimeReverseLIE_eq_compLipschitzL] using
        mul_norm_sq_le_toQuadraticForm'_compLipschitzL _ ha p ξ)
    (fun i j ↦ (LinearIsometryEquiv.norm_map _ _).trans_le (hak i j))
    (fun i ↦ (LinearIsometryEquiv.norm_map _ _).trans_le (hbk i))
    ((LinearIsometryEquiv.norm_map _ c).trans_le hck) hδ hδT (terminalDataTimeReverseL d)
  rw [norm_terminalDataTimeReverseL_apply] at h
  refine le_of_eq_of_le ?_ h
  simp only [euclideanTerminalSolutionBUCRestrictL, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.norm_map]

end TauCeti.ParabolicC2HolderSpace
