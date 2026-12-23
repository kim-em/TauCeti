/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.EllipticRegularity
public import TauCeti.Analysis.PDE.Vortex.Fredholm
public import TauCeti.Analysis.PDE.Vortex.Gauge.Symbol
public import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.SoftMin
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.PDE.Vortex.Multiplier
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Exp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Measure.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential decay on the Sobolev scale for the right inverse at a plane vortex

At a plane vortex $`x`, the gauge-fixed operator $`L_x = d_0^* \oplus d_1`
({forward_lean (ns := TauCeti.Vortex)}`gaugeFixedOperator`) has a bounded weak right inverse $`Q` on
$`L^2(\mathbb{C}; \mathbb{R}^4)`: $`Q f` is the weak solution of $`L_x y = f` orthogonal to the weak
kernel
({name (full := TauCeti.Vortex.exists_continuousLinearMap_isMinimalGaugeFixedWeakSolution)}`exists_continuousLinearMap_isMinimalGaugeFixedWeakSolution`).
With $`\rho(z) = \sqrt{1 + |z|^2}` and $`|c| < 1/2`, it satisfies the weighted $`L^2` estimate
$`\|\exp(c \rho) Q f\|_2 \le K \|\exp(c \rho) f\|_2`
({name (full := TauCeti.Vortex.exists_eLpNorm_exp_mul_smul_le_of_integral_inner_gaugeFixedAdjoint_eq)}`exists_eLpNorm_exp_mul_smul_le_of_integral_inner_gaugeFixedAdjoint_eq`),
and it gains one derivative on the unweighted Sobolev scale
({name (full := TauCeti.Vortex.mem_sobolevFields_natCast_add_one_of_integral_inner_gaugeFixedAdjoint_eq)}`mem_sobolevFields_natCast_add_one_of_integral_inner_gaugeFixedAdjoint_eq`).
This file combines the two: $`Q` gains one derivative on the exponentially weighted Sobolev scale,

$`\exp(c \rho) f \in H^k \implies \exp(c \rho) Q f \in H^{k+1}`,

for every $`k` and every $`|c| < 1/2`. For $`c > 0` this says that $`Q` maps inputs decaying like
$`\exp(-c \rho)` together with $`k` derivatives to outputs decaying at the same rate together with
$`k + 1` derivatives. These are the decay properties of the inverse used to correct approximate
solutions built from plane vortices, whose errors decay exponentially away from the vortex cores.

The argument is a weighted elliptic bootstrap. For a smooth real weight $`w`, the Leibniz rule
$`L_x^*(w(\eta)) = w(L_x^*, \eta) + \sigma\cdot(dw)(\eta)` of the adjoint
({name (full := TauCeti.Vortex.gaugeFixedAdjoint_fun_smul)}`gaugeFixedAdjoint_fun_smul`), where
$`\sigma^*` is minus the transpose of the principal symbol $`\sigma` of $`L_x`
({name (full := TauCeti.Vortex.inner_gaugeFixedOperatorSymbol)}`inner_gaugeFixedOperatorSymbol`),
shows that $`w y` is a weak solution of

$`L_x (w y) = w f + \sigma(dw) y`

whenever $`y` is a weak solution of $`L_x y = f`
({forward (full := TauCeti.Vortex.integral_inner_fun_smul_gaugeFixedAdjoint_eq)}`integral_inner_fun_smul_gaugeFixedAdjoint_eq`).
For the weight $`w = \exp(c \rho)` the commutator is $`\sigma(dw) y = c \sigma(d\rho) (w y)`, a
multiplication of $`w y` by a matrix whose entries are constant multiples of the derivatives
$`\langle z, e \rangle / \rho(z)` of $`\rho`. These have bounded derivatives of every order
({name}`TauCeti.exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le_of_le_neg_half`), so
the multiplication preserves $`H^j`
({name (full := TauCeti.Vortex.mulVec_mem_sobolevFields_natCast)}`mulVec_mem_sobolevFields_natCast`).
Starting from $`w y \in L^2`, which the weighted $`L^2` estimate supplies, the unweighted bootstrap
applied to $`w y` then raises its regularity one step at a time up to $`H^{k+1}`.

## Main results

* {forward (full := TauCeti.Vortex.integral_inner_fun_smul_gaugeFixedAdjoint_eq)}`integral_inner_fun_smul_gaugeFixedAdjoint_eq`:
  the weak Leibniz rule $`L_x (w y) = w f + \sigma(dw) y`.
* {forward (full := TauCeti.Vortex.gaugeFixedOperatorSymbol_fderiv_exp_mul_sqrt_add_norm_sq)}`gaugeFixedOperatorSymbol_fderiv_exp_mul_sqrt_add_norm_sq`,
  {forward (full := TauCeti.Vortex.integral_inner_exp_mul_smul_gaugeFixedAdjoint_eq)}`integral_inner_exp_mul_smul_gaugeFixedAdjoint_eq`:
  for $`w = \exp(c \rho)` the commutator is the multiplication of $`w y` by the smooth matrix
  {forward_lean (ns := TauCeti.Vortex)}`expWeightCoeff c`, whose entries have bounded derivatives of
  every order
  ({forward (full := TauCeti.Vortex.exists_norm_iteratedFDeriv_expWeightCoeff_le)}`exists_norm_iteratedFDeriv_expWeightCoeff_le`),
  with one bound for all entries
  ({forward (full := TauCeti.Vortex.exists_forall_norm_iteratedFDeriv_expWeightCoeff_le)}`exists_forall_norm_iteratedFDeriv_expWeightCoeff_le`).
* {forward (full := TauCeti.Vortex.fderivWeightCoeff)}`fderivWeightCoeff`,
  {forward (full := TauCeti.Vortex.gaugeFixedOperatorSymbol_fderiv_exp_mul)}`gaugeFixedOperatorSymbol_fderiv_exp_mul`,
  {forward (full := TauCeti.Vortex.integral_inner_exp_mul_smul_gaugeFixedAdjoint_eq_fderivWeightCoeff)}`integral_inner_exp_mul_smul_gaugeFixedAdjoint_eq_fderivWeightCoeff`:
  for a general smooth weight $`w = \exp(c \varphi)` the commutator is the multiplication of $`w y`
  by the matrix {forward_lean (ns := TauCeti.Vortex)}`fderivWeightCoeff φ c`, whose entries are $`c`
  times derivatives of $`\varphi`
  ({forward (full := TauCeti.Vortex.norm_iteratedFDeriv_fderivWeightCoeff_le)}`norm_iteratedFDeriv_fderivWeightCoeff_le`);
  for $`\varphi = \rho` this is {forward_lean (ns := TauCeti.Vortex)}`expWeightCoeff c`
  ({forward (full := TauCeti.Vortex.expWeightCoeff_eq_fderivWeightCoeff)}`expWeightCoeff_eq_fderivWeightCoeff`).
  For the soft minimum $`\varphi = \operatorname{softMinDist}(b, s)` of the regularized distances to
  a finite set the entries have derivatives bounded independently of $`s`
  ({forward (full := TauCeti.Vortex.exists_forall_norm_iteratedFDeriv_fderivWeightCoeff_softMinDist_le)}`exists_forall_norm_iteratedFDeriv_fderivWeightCoeff_softMinDist_le`).
* {forward (full := TauCeti.Vortex.integral_inner_fun_smul_gaugeFixedOperator_eq)}`integral_inner_fun_smul_gaugeFixedOperator_eq`,
  {forward (full := TauCeti.Vortex.gaugeFixedAdjointSymbol_fderiv_exp_mul_sqrt_add_norm_sq)}`gaugeFixedAdjointSymbol_fderiv_exp_mul_sqrt_add_norm_sq`,
  {forward (full := TauCeti.Vortex.integral_inner_exp_mul_smul_gaugeFixedOperator_eq)}`integral_inner_exp_mul_smul_gaugeFixedOperator_eq`:
  the same for weak solutions of $`L_x^* \eta = g`, where the commutator with $`w = \exp(c \rho)` is
  the multiplication of $`w \eta` by minus the transpose of
  {forward_lean (ns := TauCeti.Vortex)}`expWeightCoeff c`.
* {forward (full := TauCeti.Vortex.exp_mul_smul_mem_sobolevFields_natCast_add_one_of_memLp)}`exp_mul_smul_mem_sobolevFields_natCast_add_one_of_memLp`:
  weighted elliptic regularity at a smooth field with bounded derivatives, for weak solutions $`y`
  with $`\exp(c \rho) y \in L^2`.
* {forward (full := TauCeti.Vortex.exp_mul_smul_mem_sobolevFields_natCast_add_one_of_integral_inner_gaugeFixedAdjoint_eq)}`exp_mul_smul_mem_sobolevFields_natCast_add_one_of_integral_inner_gaugeFixedAdjoint_eq`:
  at a plane vortex with $`|\alpha| \to 1` and $`|c| < 1/2`, the weak solution orthogonal to the
  weak kernel, that is $`Q f`, satisfies
  $`\exp(c \rho) f \in H^k \implies \exp(c \rho) Q f \in H^{k+1}`.
* {forward (full := TauCeti.Vortex.exp_mul_smul_mem_sobolevFields_natCast_add_one_of_forall_mem_framedFieldSpace)}`exp_mul_smul_mem_sobolevFields_natCast_add_one_of_forall_mem_framedFieldSpace`:
  the same at a continuous plane vortex lying in the affine field space $`A_m^k` for every $`k`.
* {forward (full := TauCeti.Vortex.exists_norm_le_mul_lpNorm_exp_mul_smul_of_integral_inner_gaugeFixedAdjoint_eq)}`exists_norm_le_mul_lpNorm_exp_mul_smul_of_integral_inner_gaugeFixedAdjoint_eq`:
  the weighted $`H^1` estimate $`\|\exp(c \rho) Q f\|_{H^1} \le K \|\exp(c \rho) f\|_2` at a bounded
  $`C^1` plane vortex with $`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity, with $`K`
  depending only on the vortex and $`c`.

The second to fourth are membership statements. The weighted $`H^1` estimate is their quantitative
form at the lowest order: $`\exp(c \rho) Q f` is a weak solution of
$`L_x (\exp(c \rho) Q f) = \exp(c \rho) f + \sigma(d \exp(c \rho)) Q f`, whose right side has $`L^2`
norm at most $`(1 + |c| K_0) \|\exp(c \rho) f\|_2` by the weighted $`L^2` estimate with constant
$`K_0`, and the coercive estimate of the $`H^1` realization of $`L_x`
({name (full := TauCeti.Vortex.exists_norm_sq_le_mul_norm_sobolevGaugeFixedOperator_sq_add)}`exists_norm_sq_le_mul_norm_sobolevGaugeFixedOperator_sq_add`)
turns this into an $`H^1` bound. The norm estimates
$`\|\exp(c \rho) Q f\|_{H^{k+1}} \le K \|\exp(c \rho) f\|_{H^k}` of every order are proved in
{module -checked}`TauCeti.Analysis.PDE.Vortex.EllipticEstimate`.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped Topology RealInnerProductSpace ContDiff

namespace TauCeti.Vortex

variable {x y f : ℂ → EuclideanSpace ℝ (Fin 4)}

/-! ### The weak Leibniz rule -/

/-- The weak Leibniz rule for either operator. Let {lean}`T` be the test operator, satisfying the
Leibniz rule $`T (w v) = w T v + \sigma'(dw) v` and sending smooth compactly supported fields to
continuous compactly supported ones, and let {lean}`σ` be minus the transpose of {lean}`σ'`. If
$`y \in L^2` is a weak solution of $`T^* y = f` with $`f \in L^2`, then $`w y` is a weak solution of
$`T^* (w y) = w f + \sigma(dw) y`. -/
private theorem integral_inner_fun_smul_eq
    {T : (ℂ → EuclideanSpace ℝ (Fin 4)) → ℂ → EuclideanSpace ℝ (Fin 4)}
    {σ σ' : (ℂ →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {w : ℂ → ℝ}
    (hw : ContDiff ℝ ∞ w)
    (hTw : ∀ v : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ v → ∀ z,
      T (fun t ↦ w t • v t) z = w z • T v z + σ' (fderiv ℝ w z) (v z))
    (hT : ∀ v : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ v → HasCompactSupport v →
      Continuous (T v) ∧ HasCompactSupport (T v))
    (hσ : ∀ d a b, ⟪σ d a, b⟫ = -⟪a, σ' d b⟫) (hy : MemLp y 2 volume) (hf : MemLp f 2 volume)
    (hweak : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z, ⟪y z, T η z⟫ = ∫ z, ⟪f z, η z⟫)
    {η : ℂ → EuclideanSpace ℝ (Fin 4)} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∫ z, ⟪w z • y z, T η z⟫ = ∫ z, ⟪w z • f z + σ (fderiv ℝ w z) (y z), η z⟫ := by
  have hwη : ContDiff ℝ ∞ (fun z ↦ w z • η z) := hw.smul hη
  have hwηc : HasCompactSupport (fun z ↦ w z • η z) := HasCompactSupport.smul_left (f := w) hηc
  -- The commutator `S = σ'(dw) η` of the test operator is continuous with compact support.
  set S : ℂ → EuclideanSpace ℝ (Fin 4) := fun z ↦ T (fun t ↦ w t • η t) z - w z • T η z
  have hS (z : ℂ) : S z = σ' (fderiv ℝ w z) (η z) := by
    simp only [S, hTw η hη z, add_sub_cancel_left]
  have hSL : MemLp S 2 volume :=
    ((hT _ hwη hwηc).1.sub (hw.continuous.smul (hT η hη hηc).1)).memLp_of_hasCompactSupport
      ((hT _ hwη hwηc).2.sub (HasCompactSupport.smul_left (f := w) (hT η hη hηc).2))
  have hwηL : MemLp (fun z ↦ w z • η z) 2 volume :=
    hwη.continuous.memLp_of_hasCompactSupport hwηc
  have hTL : MemLp (T fun t ↦ w t • η t) 2 volume :=
    (hT _ hwη hwηc).1.memLp_of_hasCompactSupport (hT _ hwη hwηc).2
  -- Pointwise, both sides differ from the test against `w η` by the pairing of `y` with `S`.
  have hl (z : ℂ) : ⟪w z • y z, T η z⟫ = ⟪y z, T (fun t ↦ w t • η t) z⟫ - ⟪y z, S z⟫ := by
    simp only [S, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hr (z : ℂ) : ⟪w z • f z + σ (fderiv ℝ w z) (y z), η z⟫ =
      ⟪f z, w z • η z⟫ - ⟪y z, S z⟫ := by
    rw [inner_add_left, hσ, ← hS, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [integral_congr_ae (.of_forall hl), integral_congr_ae (.of_forall hr),
    integral_sub (hy.integrable_inner (𝕜 := ℝ) hTL) (hy.integrable_inner (𝕜 := ℝ) hSL),
    integral_sub (hf.integrable_inner (𝕜 := ℝ) hwηL) (hy.integrable_inner (𝕜 := ℝ) hSL),
    hweak _ hwη hwηc]

/-- *The weak Leibniz rule for the gauge-fixed operator.* Let {lean}`x` be continuous and let
{lean}`y` be a square-integrable weak solution of $`L_x y = f` with $`f \in L^2`, tested against
smooth compactly supported fields. For a smooth real weight {lean}`w`, the field $`w y` is a weak
solution of $`L_x (w y) = w f + \sigma(dw) y`, where $`\sigma` is the principal symbol of $`L_x`
({name}`gaugeFixedOperatorSymbol`). -/
theorem integral_inner_fun_smul_gaugeFixedAdjoint_eq (hx : Continuous x) {w : ℂ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hy : MemLp y 2 volume) (hf : MemLp f 2 volume)
    (hweak : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫)
    {η : ℂ → EuclideanSpace ℝ (Fin 4)} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∫ z, ⟪w z • y z, gaugeFixedAdjoint x η z⟫ =
      ∫ z, ⟪w z • f z + gaugeFixedOperatorSymbol (fderiv ℝ w z) (y z), η z⟫ :=
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  integral_inner_fun_smul_eq hw (fun v hv z ↦ gaugeFixedAdjoint_fun_smul x
      (hw.differentiable (by simp) z) (hv.differentiable (by simp) z))
    (fun v hv hvc ↦ ⟨continuous_gaugeFixedAdjoint hx (hv.of_le h1),
      hasCompactSupport_gaugeFixedAdjoint hvc⟩)
    inner_gaugeFixedOperatorSymbol hy hf hweak hη hηc

/-! ### The commutator with the exponential weight -/

/-- The complex numbers $`e(i, j)` such that the principal symbol of $`L_x` at a real covector $`d`
is the matrix $`(d(e(i, j)))`. -/
private def symbolDirection : Fin 4 → Fin 4 → ℂ :=
  ![![1, I, 0, 0], ![I, -1, 0, 0], ![0, 0, 1, -I], ![0, 0, I, 1]]

/-- The coefficients of the commutator of $`L_x` with the weight $`\exp(c \varphi)` of a real
function {lean}`φ`: the entry $`(i, j)` is $`c \, d\varphi(e(i, j))`, where $`e(i, j)` is the
complex number with $`\sigma(d) = (d(e(i, j)))` for the principal symbol $`\sigma` of $`L_x`.
Multiplying a field $`v` by this matrix gives $`\sigma(d \exp(c \varphi)) v / \exp(c \varphi)`
({forward}`gaugeFixedOperatorSymbol_fderiv_exp_mul`). For the radial weight
$`\varphi(z) = \sqrt{1 + |z|^2}` these are the coefficients {lean}`expWeightCoeff c`
({forward}`expWeightCoeff_eq_fderivWeightCoeff`). -/
def fderivWeightCoeff (φ : ℂ → ℝ) (c : ℝ) (i j : Fin 4) (z : ℂ) : ℝ :=
  c * fderiv ℝ φ z (symbolDirection i j)

/-- The commutator of $`L_x` with the weight $`w = \exp(c \varphi)`: $`\sigma(dw) v` is the
multiplication of $`w v` by the matrix {lean}`fderivWeightCoeff φ c`. -/
theorem gaugeFixedOperatorSymbol_fderiv_exp_mul {φ : ℂ → ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (c : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedOperatorSymbol (fderiv ℝ (fun t ↦ Real.exp (c * φ t)) z) v =
      WithLp.toLp 2 (fun i ↦ ∑ j : Fin 4,
        fderivWeightCoeff φ c i j z * (Real.exp (c * φ z) • v) j) := by
  rw [((hφ.hasFDerivAt.const_mul c).exp).fderiv]
  ext i
  fin_cases i <;>
    simp [gaugeFixedOperatorSymbol_def, fderivWeightCoeff, symbolDirection, Fin.sum_univ_four] <;>
    ring

/-- The coefficients of the commutator with the weight $`\exp(c \varphi)` are smooth when {lean}`φ`
is. -/
theorem contDiff_fderivWeightCoeff {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (i j : Fin 4) :
    ContDiff ℝ ∞ (fderivWeightCoeff φ c i j) :=
  contDiff_const.mul ((hφ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)

/-- The derivatives of the coefficients of the commutator with the weight $`\exp(c \varphi)` are
bounded by $`|c|` times the derivatives of {lean}`φ` of one order higher. -/
theorem norm_iteratedFDeriv_fderivWeightCoeff_le {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ)
    (i j : Fin 4) (n : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ n (fderivWeightCoeff φ c i j) z‖ ≤
      |c| * ‖iteratedFDeriv ℝ (n + 1) φ z‖ := by
  set L : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := c • ContinuousLinearMap.apply ℝ ℝ (symbolDirection i j)
  have hL : ‖L‖ ≤ |c| := by
    have he : ‖symbolDirection i j‖ ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp [symbolDirection]
    refine (ContinuousLinearMap.opNorm_smul_le c
      (ContinuousLinearMap.apply ℝ ℝ (symbolDirection i j))).trans ?_
    rw [Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg c) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d ↦ ?_
    rw [ContinuousLinearMap.apply_apply, mul_comm]
    exact (d.le_opNorm _).trans (by gcongr)
  have heq : fderivWeightCoeff φ c i j = L ∘ fderiv ℝ φ := by
    funext z
    simp [L, fderivWeightCoeff]
  rw [heq, ← norm_iteratedFDeriv_fderiv]
  refine (L.norm_iteratedFDeriv_comp_left (hφ.fderiv_right (m := ∞) le_rfl).contDiffAt
    (by exact_mod_cast le_top)).trans ?_
  gcongr

/-- The coefficients of the commutator with the weight $`\exp(c \Phi)`,
$`\Phi = \operatorname{softMinDist}(b, s)` the soft minimum of the regularized distances to a finite
set $`s`, have derivatives through order {lean}`k` bounded by one constant, uniformly in the entry
and in the set $`s`. -/
theorem exists_forall_norm_iteratedFDeriv_fderivWeightCoeff_softMinDist_le {b : ℝ} (hb : 0 < b)
    (c : ℝ) (k : ℕ) :
    ∃ M ≥ 0, ∀ (s : Finset ℂ) (i j : Fin 4), ∀ n ≤ k, ∀ z,
      ‖iteratedFDeriv ℝ n (fderivWeightCoeff (softMinDist b s) c i j) z‖ ≤ M := by
  obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDeriv_softMinDist_le (E := ℂ) hb (k + 1)
  refine ⟨|c| * max C 0, by positivity, fun s i j n hn z ↦
    (norm_iteratedFDeriv_fderivWeightCoeff_le (contDiff_softMinDist hb s) c i j n z).trans ?_⟩
  gcongr
  exact (hC s z (n + 1) (by omega) (by omega)).trans (le_max_left _ _)

/-- The coefficients of the commutator of $`L_x` with the weight $`\exp(c \rho)`,
$`\rho(z) = \sqrt{1 + |z|^2}`: the entry $`(i, j)` is $`c \langle z, e(i, j) \rangle / \rho(z)`,
where $`e(i, j)` is the complex number with $`\sigma(d) = (d(e(i, j)))` for the principal symbol
$`\sigma` of $`L_x`. Multiplying a field $`v` by this matrix gives
$`\sigma(d \exp(c \rho)) v / \exp(c \rho)`
({forward}`gaugeFixedOperatorSymbol_fderiv_exp_mul_sqrt_add_norm_sq`). -/
def expWeightCoeff (c : ℝ) (i j : Fin 4) (z : ℂ) : ℝ :=
  inner ℝ z (c • symbolDirection i j) * (1 + ‖z‖ ^ 2) ^ (-(1 / 2) : ℝ)

/-- The coefficients of the commutator with the radial weight $`\exp(c \rho)` are those of
{name}`fderivWeightCoeff` for $`\varphi = \rho`, $`\rho(z) = \sqrt{1 + |z|^2}`. -/
theorem expWeightCoeff_eq_fderivWeightCoeff (c : ℝ) :
    expWeightCoeff c = fderivWeightCoeff (fun t ↦ √(1 + ‖t‖ ^ 2)) c := by
  funext i j z
  have hρ : ((1 + ‖z‖ ^ 2) ^ (-(1 / 2) : ℝ)) = (√(1 + ‖z‖ ^ 2))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  have hd := hasFDerivAt_sqrt_add_norm_sub_sq (b := 1) (x₀ := (0 : ℂ)) (x := z) (by positivity)
  simp only [sub_zero] at hd
  rw [expWeightCoeff, fderivWeightCoeff, hd.fderiv, hρ]
  simp
  ring

/-- The coefficients of the commutator with the weight $`\exp(c \rho)` are smooth. -/
theorem contDiff_expWeightCoeff (c : ℝ) (i j : Fin 4) : ContDiff ℝ ∞ (expWeightCoeff c i j) :=
  (contDiff_id.inner ℝ contDiff_const).mul (contDiff_one_add_norm_sq_rpow _)

/-- The coefficients of the commutator with the weight $`\exp(c \rho)` have bounded derivatives
through every order {lean}`k`. -/
theorem exists_norm_iteratedFDeriv_expWeightCoeff_le (c : ℝ) (i j : Fin 4) (k : ℕ) :
    ∃ M ≥ 0, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (expWeightCoeff c i j) z‖ ≤ M :=
  have ⟨M, hM⟩ := exists_forall_norm_iteratedFDeriv_le_of_forall_exists fun n _ ↦
    exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le_of_le_neg_half
      (c • symbolDirection i j) le_rfl n
  ⟨M, (nonneg_and_norm_le_of_norm_iteratedFDeriv_le hM).1, hM⟩

/-- The coefficients of the commutator with the weight $`\exp(c \rho)` have derivatives through
order {lean}`k` bounded by one constant, uniformly in the entry. -/
theorem exists_forall_norm_iteratedFDeriv_expWeightCoeff_le (c : ℝ) (k : ℕ) :
    ∃ M ≥ 0, ∀ i j, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (expWeightCoeff c i j) z‖ ≤ M := by
  choose M hM hMb using fun i j ↦ exists_norm_iteratedFDeriv_expWeightCoeff_le c i j k
  obtain ⟨N, hN⟩ := Finite.exists_le fun p : Fin 4 × Fin 4 ↦ M p.1 p.2
  exact ⟨N, (hM 0 0).trans (hN (0, 0)), fun i j n hn z ↦ (hMb i j n hn z).trans (hN (i, j))⟩

/-- The commutator of $`L_x` with the weight $`w = \exp(c \rho)`: $`\sigma(dw) v` is the
multiplication of $`w v` by the matrix {lean}`expWeightCoeff c`. -/
theorem gaugeFixedOperatorSymbol_fderiv_exp_mul_sqrt_add_norm_sq (c : ℝ) (z : ℂ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedOperatorSymbol (fderiv ℝ (fun t : ℂ ↦ Real.exp (c * √(1 + ‖t‖ ^ 2))) z) v =
      WithLp.toLp 2 (fun i ↦ ∑ j : Fin 4,
        expWeightCoeff c i j z * (Real.exp (c * √(1 + ‖z‖ ^ 2)) • v) j) := by
  rw [expWeightCoeff_eq_fderivWeightCoeff]
  exact gaugeFixedOperatorSymbol_fderiv_exp_mul
    ((contDiff_sqrt_add_norm_sq (n := 1) one_pos).differentiable one_ne_zero z) c v

/-- *The weighted weak equation for a general weight.* Let {lean}`x` be continuous and let {lean}`y`
be a square-integrable weak solution of $`L_x y = f` with $`f \in L^2`, tested against smooth
compactly supported fields. For a smooth real function {lean}`φ` and $`Y = \exp(c \varphi) y`, the
field $`Y` is a weak solution of $`L_x Y = \exp(c \varphi) f + A Y`, where
{forward_lean}`A = fderivWeightCoeff φ c` is the matrix of the commutator of $`L_x` with the weight.
-/
theorem integral_inner_exp_mul_smul_gaugeFixedAdjoint_eq_fderivWeightCoeff (hx : Continuous x)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hy : MemLp y 2 volume) (hf : MemLp f 2 volume)
    (hweak : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫) {c : ℝ}
    {η : ℂ → EuclideanSpace ℝ (Fin 4)} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∫ z, ⟪Real.exp (c * φ z) • y z, gaugeFixedAdjoint x η z⟫ =
      ∫ z, ⟪Real.exp (c * φ z) • f z + WithLp.toLp 2 (fun i ↦ ∑ j : Fin 4,
        fderivWeightCoeff φ c i j z * (Real.exp (c * φ z) • y z) j), η z⟫ := by
  rw [integral_inner_fun_smul_gaugeFixedAdjoint_eq hx (contDiff_const.mul hφ).exp hy hf hweak hη
    hηc]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [gaugeFixedOperatorSymbol_fderiv_exp_mul (hφ.differentiable (by simp) z)]

/-- *The weighted weak equation.* Let {lean}`x` be continuous and let {lean}`y` be a
square-integrable weak solution of $`L_x y = f` with $`f \in L^2`, tested against smooth compactly
supported fields. With $`\rho(z) = \sqrt{1 + |z|^2}` and $`Y = \exp(c \rho) y`, the field $`Y` is a
weak solution of $`L_x Y = \exp(c \rho) f + A Y`, where {forward_lean}`A = expWeightCoeff c` is the
matrix of the commutator of $`L_x` with the weight. -/
theorem integral_inner_exp_mul_smul_gaugeFixedAdjoint_eq (hx : Continuous x)
    (hy : MemLp y 2 volume) (hf : MemLp f 2 volume)
    (hweak : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫) {c : ℝ}
    {η : ℂ → EuclideanSpace ℝ (Fin 4)} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∫ z, ⟪Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z, gaugeFixedAdjoint x η z⟫ =
      ∫ z, ⟪Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z + WithLp.toLp 2 (fun i ↦ ∑ j : Fin 4,
        expWeightCoeff c i j z * (Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) j), η z⟫ := by
  rw [expWeightCoeff_eq_fderivWeightCoeff]
  exact integral_inner_exp_mul_smul_gaugeFixedAdjoint_eq_fderivWeightCoeff hx
    (contDiff_sqrt_add_norm_sq one_pos) hy hf hweak hη hηc

/-! ### The weighted weak equation for the adjoint -/

/-- *The weak Leibniz rule for the adjoint.* Let {lean}`x` be continuous and let {lean}`η` be a
square-integrable weak solution of $`L_x^* \eta = g` with $`g \in L^2`, in the sense that
$`\int \langle \eta, L_x v \rangle = \int \langle g, v \rangle` for every smooth compactly supported
field {lean}`v`. For a smooth real weight {lean}`w`, the field $`w \eta` is a weak solution of
$`L_x^*(w(\eta)) = w(g) + \sigma\cdot(dw)(\eta)`, where $`\sigma^*` is the principal symbol of
$`L_x^*` ({name}`gaugeFixedAdjointSymbol`). -/
theorem integral_inner_fun_smul_gaugeFixedOperator_eq (hx : Continuous x) {w : ℂ → ℝ}
    (hw : ContDiff ℝ ∞ w) {η g : ℂ → EuclideanSpace ℝ (Fin 4)} (hη : MemLp η 2 volume)
    (hg : MemLp g 2 volume)
    (hweak : ∀ v : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ z, ⟪η z, gaugeFixedOperator x v z⟫ = ∫ z, ⟪g z, v z⟫)
    {v : ℂ → EuclideanSpace ℝ (Fin 4)} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    ∫ z, ⟪w z • η z, gaugeFixedOperator x v z⟫ =
      ∫ z, ⟪w z • g z + gaugeFixedAdjointSymbol (fderiv ℝ w z) (η z), v z⟫ :=
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  integral_inner_fun_smul_eq hw (fun u hu z ↦ gaugeFixedOperator_fun_smul x
      (hw.differentiable (by simp) z) (hu.differentiable (by simp) z))
    (fun u hu huc ↦ ⟨continuous_gaugeFixedOperator hx (hu.of_le h1),
      hasCompactSupport_gaugeFixedOperator huc⟩)
    (fun d a b ↦ by
      rw [real_inner_comm (gaugeFixedOperatorSymbol d b), inner_gaugeFixedOperatorSymbol, neg_neg,
        real_inner_comm])
    hη hg hweak hv hvc

/-- The commutator of $`L_x^*` with the weight $`w = \exp(c \varphi)`: $`\sigma\cdot(dw)(v)` is the
multiplication of $`w v` by minus the transpose of the matrix {lean}`fderivWeightCoeff φ c`. -/
theorem gaugeFixedAdjointSymbol_fderiv_exp_mul {φ : ℂ → ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (c : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedAdjointSymbol (fderiv ℝ (fun t ↦ Real.exp (c * φ t)) z) v =
      WithLp.toLp 2 (fun i ↦ ∑ j : Fin 4,
        -fderivWeightCoeff φ c j i z * (Real.exp (c * φ z) • v) j) := by
  rw [((hφ.hasFDerivAt.const_mul c).exp).fderiv]
  ext i
  fin_cases i <;>
    simp [gaugeFixedAdjointSymbol_def, fderivWeightCoeff, symbolDirection, Fin.sum_univ_four] <;>
    ring

/-- The commutator of $`L_x^*` with the weight $`w = \exp(c \rho)`: $`\sigma\cdot(dw)(v)` is the
multiplication of $`w v` by minus the transpose of the matrix {lean}`expWeightCoeff c`. -/
theorem gaugeFixedAdjointSymbol_fderiv_exp_mul_sqrt_add_norm_sq (c : ℝ) (z : ℂ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedAdjointSymbol (fderiv ℝ (fun t : ℂ ↦ Real.exp (c * √(1 + ‖t‖ ^ 2))) z) v =
      WithLp.toLp 2 (fun i ↦ ∑ j : Fin 4,
        -expWeightCoeff c j i z * (Real.exp (c * √(1 + ‖z‖ ^ 2)) • v) j) := by
  rw [expWeightCoeff_eq_fderivWeightCoeff]
  exact gaugeFixedAdjointSymbol_fderiv_exp_mul
    ((contDiff_sqrt_add_norm_sq (n := 1) one_pos).differentiable one_ne_zero z) c v

/-- *The weighted weak equation for the adjoint, for a general weight.* Let {lean}`x` be continuous
and let {lean}`η` be a square-integrable weak solution of $`L_x^* \eta = g` with $`g \in L^2`,
tested against $`L_x` on smooth compactly supported fields. For a smooth real function {lean}`φ` and
$`H = \exp(c \varphi) \eta`, the field $`H` is a weak solution of
$`L_x^* H = \exp(c \varphi) g + A H`, where $`A` is minus the transpose of
{lean}`fderivWeightCoeff φ c`, the matrix of the commutator of $`L_x^*` with the weight. -/
theorem integral_inner_exp_mul_smul_gaugeFixedOperator_eq_fderivWeightCoeff (hx : Continuous x)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) {η g : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hη : MemLp η 2 volume) (hg : MemLp g 2 volume)
    (hweak : ∀ v : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ z, ⟪η z, gaugeFixedOperator x v z⟫ = ∫ z, ⟪g z, v z⟫) {c : ℝ}
    {v : ℂ → EuclideanSpace ℝ (Fin 4)} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    ∫ z, ⟪Real.exp (c * φ z) • η z, gaugeFixedOperator x v z⟫ =
      ∫ z, ⟪Real.exp (c * φ z) • g z + WithLp.toLp 2 (fun i ↦ ∑ j : Fin 4,
        -fderivWeightCoeff φ c j i z * (Real.exp (c * φ z) • η z) j), v z⟫ := by
  rw [integral_inner_fun_smul_gaugeFixedOperator_eq hx (contDiff_const.mul hφ).exp hη hg hweak hv
    hvc]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [gaugeFixedAdjointSymbol_fderiv_exp_mul (hφ.differentiable (by simp) z)]

/-- *The weighted weak equation for the adjoint.* Let {lean}`x` be continuous and let {lean}`η` be a
square-integrable weak solution of $`L_x^* \eta = g` with $`g \in L^2`, tested against $`L_x` on
smooth compactly supported fields. With $`\rho(z) = \sqrt{1 + |z|^2}` and $`H = \exp(c \rho) \eta`,
the field $`H` is a weak solution of $`L_x^* H = \exp(c \rho) g + A H`, where $`A` is minus the
transpose of {lean}`expWeightCoeff c`, the matrix of the commutator of $`L_x^*` with the weight. -/
theorem integral_inner_exp_mul_smul_gaugeFixedOperator_eq (hx : Continuous x)
    {η g : ℂ → EuclideanSpace ℝ (Fin 4)} (hη : MemLp η 2 volume) (hg : MemLp g 2 volume)
    (hweak : ∀ v : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ z, ⟪η z, gaugeFixedOperator x v z⟫ = ∫ z, ⟪g z, v z⟫) {c : ℝ}
    {v : ℂ → EuclideanSpace ℝ (Fin 4)} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    ∫ z, ⟪Real.exp (c * √(1 + ‖z‖ ^ 2)) • η z, gaugeFixedOperator x v z⟫ =
      ∫ z, ⟪Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z + WithLp.toLp 2 (fun i ↦ ∑ j : Fin 4,
        -expWeightCoeff c j i z * (Real.exp (c * √(1 + ‖z‖ ^ 2)) • η z) j), v z⟫ := by
  rw [expWeightCoeff_eq_fderivWeightCoeff]
  exact integral_inner_exp_mul_smul_gaugeFixedOperator_eq_fderivWeightCoeff hx
    (contDiff_sqrt_add_norm_sq one_pos) hη hg hweak hv hvc

/-! ### Weighted regularity -/

/-- *Weighted elliptic regularity for the gauge-fixed operator.* Let {lean}`x` be a smooth field
whose coordinates have bounded derivatives through order {lean}`k`, and let {lean}`y` be a
square-integrable weak solution of $`L_x y = f` with $`f \in L^2`, tested against smooth compactly
supported fields. Put $`\rho(z) = \sqrt{1 + |z|^2}` and let {lean}`c` be real. If $`\exp(c \rho) y`
is square integrable and $`\exp(c \rho) f \in H^k`, then $`\exp(c \rho) y \in H^{k+1}`. -/
theorem exp_mul_smul_mem_sobolevFields_natCast_add_one_of_memLp (k : ℕ)
    (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ k, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hy : MemLp y 2 volume) (hf : MemLp f 2 volume)
    (hweak : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫) {c : ℝ}
    (hwy : MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) 2 volume)
    (hwf : (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) ∈ sobolevFields k) :
    (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) ∈ sobolevFields (k + 1) :=
  mem_sobolevFields_natCast_add_one_of_integral_inner_gaugeFixedAdjoint_eq_add k hx hbound
    (contDiff_expWeightCoeff c) (fun i j ↦ exists_norm_iteratedFDeriv_expWeightCoeff_le c i j k)
    hwy hwf fun _ hη hηc ↦ integral_inner_exp_mul_smul_gaugeFixedAdjoint_eq hx.continuous hy hf
      hweak hη hηc

/-- *The right inverse preserves exponential decay on the Sobolev scale.* Let {lean}`x` be a smooth
solution of the plane vortex equation with $`|\alpha| \to 1` at infinity whose coordinates have
bounded derivatives through order {lean}`k`, let $`\rho(z) = \sqrt{1 + |z|^2}` and $`|c| < 1/2`. Let
{lean}`y` be the square-integrable weak solution of $`L_x y = f` orthogonal to the weak kernel of
$`L_x`, that is the value at {lean}`f` of the weak right inverse $`Q` of
{name}`exists_continuousLinearMap_isMinimalGaugeFixedWeakSolution`. If $`\exp(c \rho) f \in H^k`,
then $`\exp(c \rho) y \in H^{k+1}`. -/
theorem exp_mul_smul_mem_sobolevFields_natCast_add_one_of_integral_inner_gaugeFixedAdjoint_eq
    (k : ℕ) (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hbound : ∀ i, ∀ n ≤ k, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    {c : ℝ} (hc : |c| < 1 / 2) {f y : Lp (EuclideanSpace ℝ (Fin 4)) 2 volume}
    (hweak : ∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
      ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫)
    (horth : ∀ u : Lp (EuclideanSpace ℝ (Fin 4)) 2 volume,
      (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪u z, gaugeFixedAdjoint x η z⟫ = 0) →
      ∫ z, ⟪y z, u z⟫ = 0)
    (hwf : (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) ∈ sobolevFields k) :
    (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) ∈ sobolevFields (k + 1) := by
  obtain ⟨K, hK⟩ := exists_eLpNorm_exp_mul_smul_le_of_integral_inner_gaugeFixedAdjoint_eq
    (μ := volume) (hx.of_le (by exact_mod_cast le_top)) hsol hlim hc
  have hwy : MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <| (hK f y hweak horth).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (memLp_of_mem_sobolevFields hwf).eLpNorm_lt_top)
  exact exp_mul_smul_mem_sobolevFields_natCast_add_one_of_memLp k hx hbound (Lp.memLp y)
    (Lp.memLp f) (fun η hη hηc ↦ hweak η (hη.of_le (by norm_cast)) hηc) hwy hwf

/-- *The right inverse at a vortex of every $`A_m^k` preserves exponential decay.* Let {lean}`x` be
a continuous solution of the plane vortex equations lying in the affine field space $`A_m^k` for
every {lean}`k`, let $`\rho(z) = \sqrt{1 + |z|^2}` and $`|c| < 1/2`. If {lean}`y` is the
square-integrable weak solution of $`L_x y = f` orthogonal to the weak kernel, then
$`\exp(c \rho) f \in H^k` implies $`\exp(c \rho) y \in H^{k+1}`, for every {lean}`k`. -/
theorem exp_mul_smul_mem_sobolevFields_natCast_add_one_of_forall_mem_framedFieldSpace
    {b : ContDiffBump (0 : ℝ)} {m : ℕ} (hx : Continuous x)
    (hmem : ∀ k : ℕ, x ∈ framedFieldSpace b m k) (hsol : ∀ z, equation x z = 0) {c : ℝ}
    (hc : |c| < 1 / 2) (k : ℕ) {f y : Lp (EuclideanSpace ℝ (Fin 4)) 2 volume}
    (hweak : ∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
      ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫)
    (horth : ∀ u : Lp (EuclideanSpace ℝ (Fin 4)) 2 volume,
      (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪u z, gaugeFixedAdjoint x η z⟫ = 0) →
      ∫ z, ⟪y z, u z⟫ = 0)
    (hwf : (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) ∈ sobolevFields k) :
    (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) ∈ sobolevFields (k + 1) :=
  exp_mul_smul_mem_sobolevFields_natCast_add_one_of_integral_inner_gaugeFixedAdjoint_eq k
    (contDiff_of_forall_mem_framedFieldSpace hx hmem) hsol
    (tendsto_normSq_of_forall_mem_framedFieldSpace hx hmem)
    (fun i n _ ↦ exists_norm_iteratedFDeriv_le_of_forall_mem_framedFieldSpace hx hmem i n) hc
    hweak horth hwf

/-! ### The weighted $`H^1` estimate -/

local notation "μ⊤" =>
  Measure.restrict (volume : Measure ℂ) ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ)

/-- The commutator of $`L_x` with the weight $`w = \exp(c \rho)` is bounded by $`|c|` times the
weighted field: $`|\sigma(dw) v| \le |c| |w v|`, since $`|dw| \le |c| w`. -/
private theorem norm_gaugeFixedOperatorSymbol_fderiv_exp_mul_sqrt_le (c : ℝ) (z : ℂ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    ‖gaugeFixedOperatorSymbol (fderiv ℝ (fun t : ℂ ↦ Real.exp (c * √(1 + ‖t‖ ^ 2))) z) v‖ ≤
      |c| * ‖Real.exp (c * √(1 + ‖z‖ ^ 2)) • v‖ := by
  have h := norm_sq_gaugeFixedOperatorSymbol
    (fderiv ℝ (fun t : ℂ ↦ Real.exp (c * √(1 + ‖t‖ ^ 2))) z) v
  rw [← mul_pow, sq_eq_sq₀ (norm_nonneg _) (by positivity)] at h
  rw [h, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_fderiv_exp_mul_sqrt_add_norm_sq_le c one_pos z)
    (norm_nonneg _)

/-- The $`L^2` mass of $`w \in H^1(\mathbb{C})^4` on a disc is at most four times the squared $`L^2`
norm of a square-integrable field {lean}`Y` with the same coordinates. -/
private theorem sum_setIntegral_value_sq_le {w : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2}
    {Y : ℂ → EuclideanSpace ℝ (Fin 4)} (hY : MemLp Y 2 volume)
    (hw : ∀ j, W1p.value (w j) =ᵐ[volume] fun z ↦ Y z j) (R : ℝ) :
    ∑ j, ∫ z in Metric.ball (0 : ℂ) R, W1p.value (w j) z ^ 2 ≤
      4 * lpNorm Y 2 volume ^ 2 := by
  have hint : Integrable (fun z ↦ ‖Y z‖ ^ 2) volume := hY.integrable_norm_pow two_ne_zero
  have hY2 := lpNorm_natCast_pow_eq_integral_norm_pow hY.aestronglyMeasurable two_ne_zero
  rw [Nat.cast_ofNat] at hY2
  have hj (j : Fin 4) :
      ∫ z in Metric.ball (0 : ℂ) R, W1p.value (w j) z ^ 2 ≤ lpNorm Y 2 volume ^ 2 := by
    rw [hY2,
      integral_congr_ae (ae_restrict_of_ae ((hw j).mono fun z hz ↦ by rw [hz]))]
    refine (integral_mono_of_nonneg (.of_forall fun z ↦ sq_nonneg _) hint.integrableOn
      (.of_forall fun z ↦ ?_)).trans
        (setIntegral_le_integral hint (.of_forall fun z ↦ by positivity))
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (Y z) j) 2
  calc ∑ j, ∫ z in Metric.ball (0 : ℂ) R, W1p.value (w j) z ^ 2
      ≤ ∑ _j : Fin 4, lpNorm Y 2 volume ^ 2 := Finset.sum_le_sum fun j _ ↦ hj j
    _ = 4 * lpNorm Y 2 volume ^ 2 := by simp

/-- The commutator $`\sigma(d \exp(c \rho)) y` of $`L_x` with the weight is square integrable when
the weighted field $`\exp(c \rho) y` is, with
$`\|\sigma(d \exp(c \rho)) y\|_2 \le |c| \|\exp(c \rho) y\|_2`. -/
private theorem memLp_and_lpNorm_gaugeFixedOperatorSymbol_le {c : ℝ}
    {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) 2 volume) :
    MemLp (fun z ↦ gaugeFixedOperatorSymbol
        (fderiv ℝ (fun t : ℂ ↦ Real.exp (c * √(1 + ‖t‖ ^ 2))) z) (y z)) 2 volume ∧
      lpNorm (fun z ↦ gaugeFixedOperatorSymbol
          (fderiv ℝ (fun t : ℂ ↦ Real.exp (c * √(1 + ‖t‖ ^ 2))) z) (y z)) 2 volume ≤
        |c| * lpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) 2 volume := by
  have hGL : MemLp (fun z ↦ gaugeFixedOperatorSymbol
      (fderiv ℝ (fun t : ℂ ↦ Real.exp (c * √(1 + ‖t‖ ^ 2))) z) (y z)) 2 volume := by
    have h := mulVec_mem_sobolevFields_natCast 0 (contDiff_expWeightCoeff c)
      (fun i j ↦ exists_norm_iteratedFDeriv_expWeightCoeff_le c i j 0) (by simpa using hy)
    simpa only [gaugeFixedOperatorSymbol_fderiv_exp_mul_sqrt_add_norm_sq] using
      memLp_of_mem_sobolevFields h
  exact ⟨hGL, lpNorm_le_mul_lpNorm_of_ae_le_mul hGL.aestronglyMeasurable hy
    (.of_forall fun z ↦ norm_gaugeFixedOperatorSymbol_fderiv_exp_mul_sqrt_le c z (y z))⟩

/-- The arithmetic closing the weighted $`H^1` estimate: if $`N^2 \le C (F^2 + S)` with
$`F \le (1 + b K) A`, $`S \le 4 B^2` and $`B \le K A`, then
$`N \le \sqrt{C ((1 + b K)^2 + 4 K^2)} A`. -/
private theorem le_sqrt_mul_of_sq_le_mul_add {N C F S B A b K : ℝ} (hC : 0 ≤ C) (hF₀ : 0 ≤ F)
    (hB₀ : 0 ≤ B) (hA : 0 ≤ A)
    (h : N ^ 2 ≤ C * (F ^ 2 + S)) (hF : F ≤ (1 + b * K) * A) (hS : S ≤ 4 * B ^ 2)
    (hB : B ≤ K * A) : N ≤ √(C * ((1 + b * K) ^ 2 + 4 * K ^ 2)) * A := by
  have hF2 := pow_le_pow_left₀ hF₀ hF 2
  have hB2 := pow_le_pow_left₀ hB₀ hB 2
  have hN2 : N ^ 2 ≤ C * ((1 + b * K) ^ 2 + 4 * K ^ 2) * A ^ 2 :=
    h.trans <| (mul_le_mul_of_nonneg_left (b := F ^ 2 + S)
      (c := ((1 + b * K) * A) ^ 2 + 4 * (K * A) ^ 2) (by linarith) hC).trans_eq (by ring)
  exact (Real.le_sqrt_of_sq_le hN2).trans_eq
    (by rw [Real.sqrt_mul_sq, abs_of_nonneg hA])

/-- *The weighted $`H^1` estimate for the right inverse.* Let {lean}`x` be a bounded $`C^1` solution
of the plane vortex equations with $`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity, let
$`\rho(z) = \sqrt{1 + |z|^2}` and $`|c| < 1/2`. There is a constant $`K` with the following
property. Let $`y` be the square-integrable weak solution of $`L_x y = f` orthogonal to the weak
kernel of $`L_x`, that is the value at $`f` of the weak right inverse $`Q` of
{name}`exists_continuousLinearMap_isMinimalGaugeFixedWeakSolution`, and suppose
$`\exp(c \rho) f \in L^2`. Then $`\exp(c \rho) y` is the value of some $`w \in H^1(\mathbb{C})^4`
with

$`\|w\|_{H^1} \le K \|\exp(c \rho) f\|_2`,

that is $`\|\exp(c \rho) Q f\|_{H^1} \le K \|\exp(c \rho) f\|_2`. The constant depends only on the
vortex and {lean}`c`.
-/
theorem exists_norm_le_mul_lpNorm_exp_mul_smul_of_integral_inner_gaugeFixedAdjoint_eq
    (hx : ContDiff ℝ 1 x) (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hcov : Tendsto (fun z ↦ covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
    {M : ℝ} (hM : ∀ z, ‖x z‖ ≤ M) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ, ∀ f y : Lp (EuclideanSpace ℝ (Fin 4)) 2 volume,
      (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫) →
      (∀ u : Lp (EuclideanSpace ℝ (Fin 4)) 2 volume,
        (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
          ∫ z, ⟪u z, gaugeFixedAdjoint x η z⟫ = 0) →
        ∫ z, ⟪y z, u z⟫ = 0) →
      MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume →
      ∃ w : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        (∀ j, W1p.value (w j) =ᵐ[volume] fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) * y z j) ∧
        ‖w‖ ≤ K * lpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume := by
  obtain ⟨K₀, hK₀⟩ := exists_eLpNorm_exp_mul_smul_le_of_integral_inner_gaugeFixedAdjoint_eq
    (μ := volume) hx hsol hlim hc
  have hxa : MemLp x ⊤ μ⊤ :=
    memLp_top_of_bound hx.continuous.aestronglyMeasurable M (.of_forall hM)
  obtain ⟨R, -, C, hC, hcoer⟩ :=
    exists_norm_sq_le_mul_norm_sobolevGaugeFixedOperator_sq_add hx hsol hlim hcov hxa.coeFn_toLp
  refine ⟨√(C * ((1 + |c| * K₀) ^ 2 + 4 * K₀ ^ 2)), fun f y hweak horth hwf ↦ ?_⟩
  have htop : (volume : Measure ℂ) = μ⊤ := (Measure.restrict_coe_opens_top _).symm
  -- The weighted field `Y = exp(c ρ) y` is square integrable, with `‖Y‖₂ ≤ K₀ ‖exp(c ρ) f‖₂`.
  have hwy : MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <| (hK₀ f y hweak horth).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hwf.eLpNorm_lt_top)
  have hB : lpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) 2 volume ≤
      K₀ * lpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.coe_toReal K₀, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hwf.eLpNorm_ne_top)
      (hK₀ f y hweak horth)
  -- The commutator `G = σ(d exp(c ρ)) y` is square integrable, with `‖G‖₂ ≤ |c| ‖Y‖₂`.
  set G : ℂ → EuclideanSpace ℝ (Fin 4) := fun z ↦
    gaugeFixedOperatorSymbol (fderiv ℝ (fun t : ℂ ↦ Real.exp (c * √(1 + ‖t‖ ^ 2))) z) (y z)
  obtain ⟨hGL, hG⟩ := memLp_and_lpNorm_gaugeFixedOperatorSymbol_le hwy
  -- `Y` is a weak solution of `L_x Y = F` with `F = exp(c ρ) f + G`, so it is the value of some
  -- `w ∈ H¹(ℂ)⁴` with `L_x w = F`.
  have hFT : MemLp ((fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) + G) 2 μ⊤ := by
    rw [← htop]
    exact hwf.add hGL
  obtain ⟨w, hwval, hLw⟩ :=
    exists_sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq hx.continuous
      hxa.coeFn_toLp hwy (f := hFT.toLp _) fun η hη hηc ↦ by
        rw [integral_inner_fun_smul_gaugeFixedAdjoint_eq hx.continuous
          (contDiff_exp_mul_sqrt_add_norm_sq c one_pos) (Lp.memLp y) (Lp.memLp f)
          (fun η hη hηc ↦ hweak η (hη.of_le (by norm_cast)) hηc) hη hηc]
        refine integral_congr_ae ?_
        filter_upwards [hFT.coeFn_toLp.filter_mono (ae_mono htop.le)] with z hz
        rw [hz, Pi.add_apply]
  refine ⟨w, fun j ↦ (hwval j).trans (.of_forall fun z ↦ by simp), ?_⟩
  -- The coercive estimate bounds `‖w‖²` by `‖F‖²` and the `L²` mass of `Y` on a disc.
  have hF : ‖hFT.toLp _‖ ≤ (1 + |c| * K₀) *
      lpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume := by
    rw [Lp.norm_toLp, toReal_eLpNorm, ← htop]
    refine (lpNorm_add_le hwf (by norm_num)).trans ?_
    nlinarith [abs_nonneg c, hB, hG]
  exact le_sqrt_mul_of_sq_le_mul_add hC (norm_nonneg _) lpNorm_nonneg
    lpNorm_nonneg (hLw ▸ hcoer w) hF (sum_setIntegral_value_sq_le hwy hwval R)
    hB

end TauCeti.Vortex
