/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Normed.Group.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak derivative of the pointwise norm

Let $`u : E \to F` take values in a real inner product space $`F`, with weak derivative $`Du` on an
open set $`\Omega` of a finite-dimensional space $`E`. Then the pointwise norm $`x \mapsto \|u x\|`
has weak derivative

$`x \mapsto (\|u(x)\|^{-1} \langle u(x), \cdot \rangle) \circ Du(x)`

on $`\Omega` ({forward}`TauCeti.HasWeakFDerivOn.norm`). Away from the zeros of $`u` this is the
classical chain rule for the norm; on the zero set it is $`0`, which Lean's convention $`0^{-1} = 0`
builds into the formula. Its operator norm is at most that of $`Du(x)`
({forward}`TauCeti.norm_inv_smul_innerSL_comp_le`), which is the pointwise inequality
$`|\nabla|u|| \le |\nabla u|`. For complex $`u`, read as functions into the real inner product space
$`\mathbb{C}`, this is the inequality behind the diamagnetic inequality, and for real $`u` it gives
the weak derivative of $`|u|`.

## Proof

The norm is not differentiable at $`0`, so it is replaced by the regularized norms
$`g_b(z) = \sqrt{b + \|z\|^2}`, $`b > 0`, which are smooth and $`1`-Lipschitz with derivative
$`(\sqrt{b + \|z\|^2})^{-1} \langle z, \cdot \rangle` ({name}`TauCeti.contDiff_sqrt_add_norm_sq`,
{name}`TauCeti.lipschitzWith_sqrt_add_norm_sq`, {name}`TauCeti.hasFDerivAt_sqrt_add_norm_sq`). The
weak chain rule for Lipschitz $`C^1` maps
({name}`TauCeti.HasWeakFDerivOn.contDiff_comp_of_lipschitzWith`) applies to each $`g_b \circ u`. On
an open set $`V` with compact closure in $`\Omega`, $`g_b \circ u \to \|u\|` uniformly as
$`b \to 0`, since $`0 \le g_b(z) - \|z\| \le \sqrt{b}`, so in $`L^1(V)`. The derivatives
$`Dg_b(u(x))` converge to $`\|u(x)\|^{-1} \langle u(x), \cdot \rangle` at every point, including the
zeros of $`u`, where both vanish, and they are bounded by $`1`, so their compositions with $`Du`
converge in $`L^1(V)` by dominated convergence. Weak derivatives pass to the limit, and locality
returns the statement to $`\Omega`.

For complex $`u + i v` with real $`u` and $`v`, the formula reads
$`D|u + i v| = |u + i v|^{-1} (u\, Du + v\, Dv)`
({forward}`TauCeti.HasWeakFDerivOn.norm_ofReal_add_I_mul`).

## Main declarations

* {forward}`TauCeti.HasWeakFDerivOn.norm`: the weak derivative of $`x \mapsto \|u x\|`.
* {forward}`TauCeti.norm_inv_smul_innerSL_comp_le`: the bound
  $`\|(\|z\|^{-1} \langle z, \cdot \rangle) \circ A\| \le \|A\|` behind
  $`|\nabla|u|| \le |\nabla u|`.
* {forward}`TauCeti.HasWeakFDerivOn.norm_ofReal_add_I_mul`: the weak derivative of the modulus of
  $`u + i v`.

## References

* E. H. Lieb and M. Loss, _Analysis_, 2nd ed., Graduate Studies in Mathematics 14, AMS (2001),
  Theorem 6.17 (the derivative of the absolute value) and Theorem 7.21 (the diamagnetic
  inequality).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- *The pointwise bound $`|\nabla|u|| \le |\nabla u|`.* Composing a continuous linear map {lean}`A`
with the derivative {lean}`‖z‖⁻¹ • innerSL ℝ z` of the norm at {lean}`z` does not increase its norm.
-/
theorem norm_inv_smul_innerSL_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : F) (A : E →L[ℝ] F) : ‖(‖z‖⁻¹ • innerSL ℝ z).comp A‖ ≤ ‖A‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [norm_smul, norm_inv, norm_norm, innerSL_apply_norm]
  exact inv_mul_le_one

/-- The derivatives of the regularized norms converge to the derivative of the norm at every
point, including $`0`, where all of them vanish. -/
private theorem tendsto_inv_sqrt_smul_innerSL {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (z : F) :
    Tendsto (fun n => (√(b n + ‖z‖ ^ 2))⁻¹ • innerSL ℝ z) atTop (𝓝 (‖z‖⁻¹ • innerSL ℝ z)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  refine Tendsto.smul_const ?_ _
  have h : Tendsto (fun n => √(b n + ‖z‖ ^ 2)) atTop (𝓝 ‖z‖) := by
    have := (hb.add_const (‖z‖ ^ 2)).sqrt
    rwa [zero_add, Real.sqrt_sq (norm_nonneg z)] at this
  exact h.inv₀ (norm_ne_zero_iff.2 hz)

/-- The derivative of the regularized norm depends continuously on the point. -/
private theorem continuous_inv_sqrt_smul_innerSL {b : ℝ} (hb : 0 < b) :
    Continuous fun z : F => (√(b + ‖z‖ ^ 2))⁻¹ • innerSL ℝ z :=
  ((continuous_const.add (continuous_norm.pow 2)).sqrt.inv₀ fun _ =>
    (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg hb (sq_nonneg _))).ne').smul (innerSL ℝ).continuous

omit [InnerProductSpace ℝ F] in
/-- On a set of finite measure, the regularized norms of {lean}`u` converge to $`\|u\|` in $`L^1`.
-/
private theorem tendsto_setLIntegral_enorm_sqrt_sub_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : μ s ≠ ∞) (u : α → F) {b : ℕ → ℝ} (hbpos : ∀ n, 0 ≤ b n)
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x in s, ‖√(b n + ‖u x‖ ^ 2) - ‖u x‖‖ₑ ∂μ) atTop (𝓝 0) := by
  -- The regularized norm exceeds the norm by at most `√b`.
  have hle (n : ℕ) (z : F) : |√(b n + ‖z‖ ^ 2) - ‖z‖| ≤ √(b n) := by
    have h₁ : ‖z‖ ≤ √(b n + ‖z‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg z)).symm.le.trans (Real.sqrt_le_sqrt (by linarith [hbpos n]))
    have h₂ := sqrt_add_norm_sub_sq_le_norm_sub_add_sqrt (b n) 0 z
    rw [sub_zero] at h₂
    rw [abs_of_nonneg (sub_nonneg.2 h₁)]
    linarith
  have hbound (n : ℕ) : ∫⁻ x in s, ‖√(b n + ‖u x‖ ^ 2) - ‖u x‖‖ₑ ∂μ ≤
      ENNReal.ofReal (√(b n)) * μ s := by
    rw [← setLIntegral_const]
    refine lintegral_mono fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hle n (u x))
  have hlim : Tendsto (fun n => ENNReal.ofReal (√(b n)) * μ s) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n => √(b n)) atTop (𝓝 0) := by
      simpa using hb.sqrt
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hsqrt) (Or.inr hs)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    hbound

/-- The candidate weak derivative $`(\|u\|^{-1} \langle u, \cdot \rangle) \circ Du` of $`\|u\|` is
integrable wherever {lean}`Du` is. It is measurable as the pointwise limit of the derivatives of the
regularized norms.
-/
private theorem integrableOn_norm_inv_smul_innerSL_comp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {s : Set α} {u : α → F}
    {Du : α → E →L[ℝ] F} (hu : AEStronglyMeasurable u (μ.restrict s)) (hDu : IntegrableOn Du s μ) :
    IntegrableOn (fun x => (‖u x‖⁻¹ • innerSL ℝ (u x)).comp (Du x)) s μ := by
  have hbpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  refine Integrable.mono' hDu.norm (aestronglyMeasurable_of_tendsto_ae atTop (fun n =>
      (ContinuousLinearMap.compL ℝ E F ℝ).continuous₂.comp_aestronglyMeasurable₂
        ((continuous_inv_sqrt_smul_innerSL (hbpos n)).comp_aestronglyMeasurable hu)
        hDu.aestronglyMeasurable) (.of_forall fun x => ?_))
    (.of_forall fun x => norm_inv_smul_innerSL_comp_le _ _)
  exact ((ContinuousLinearMap.compL ℝ E F ℝ).flip (Du x)).continuous.tendsto _ |>.comp
    (tendsto_inv_sqrt_smul_innerSL tendsto_one_div_add_atTop_nhds_zero_nat (u x))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {u : E → F} {Du : E → E →L[ℝ] F}

/-- *The weak derivative of the pointwise norm.* If {lean}`u` has weak derivative {lean}`Du` on
{lean}`Ω`, then $`x \mapsto \|u x\|` has weak derivative
$`x \mapsto (\|u(x)\|^{-1} \langle u(x), \cdot \rangle) \circ Du(x)` on {lean}`Ω`; on the zero set
of {lean}`u` this vanishes. Its norm is at most $`\|Du(x)\|`
({name}`TauCeti.norm_inv_smul_innerSL_comp_le`). -/
protected theorem HasWeakFDerivOn.norm (hu : HasWeakFDerivOn μ Ω u Du) :
    HasWeakFDerivOn μ Ω (fun x => ‖u x‖) fun x => (‖u x‖⁻¹ • innerSL ℝ (u x)).comp (Du x) := by
  have : CompleteSpace F := hu.completeSpace
  -- It suffices to work on an open set `V` with compact closure in `Ω`.
  refine hasWeakFDerivOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ => ?_
  have hVμ : μ V ≠ ∞ := ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  have huV : IntegrableOn u V μ :=
    (hu.locallyIntegrableOn.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure
  have hDuV : IntegrableOn Du V μ :=
    (hu.locallyIntegrableOn_deriv.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure
  -- The regularization parameters `bₙ = 1 / (n + 1)`.
  set b : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hbpos (n : ℕ) : 0 < b n := Nat.one_div_pos_of_nat
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- The chain rule for each regularization `√(bₙ + ‖u‖²)`.
  have happrox (n : ℕ) : HasWeakFDerivOn μ V (fun x => √(b n + ‖u x‖ ^ 2))
      fun x => ((√(b n + ‖u x‖ ^ 2))⁻¹ • innerSL ℝ (u x)).comp (Du x) := by
    have h := (hu.mono (subset_closure.trans hVΩ)).contDiff_comp_of_lipschitzWith
      (contDiff_sqrt_add_norm_sq (hbpos n)) (lipschitzWith_sqrt_add_norm_sq (hbpos n).le)
    simpa only [(hasFDerivAt_sqrt_add_norm_sq (add_pos_of_pos_of_nonneg (hbpos n)
      (sq_nonneg _)).ne').fderiv] using h
  refine hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
    (show IntegrableOn (fun x => ‖u x‖) V μ from huV.norm).locallyIntegrableOn
    (fun v => IntegrableOn.locallyIntegrableOn ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp
      (integrableOn_norm_inv_smul_innerSL_comp huV.aestronglyMeasurable hDuV)))
    happrox (tendsto_setLIntegral_enorm_sqrt_sub_norm hVμ u (fun n => (hbpos n).le) hb) ?_
  -- The derivatives converge in `L¹(V)` by dominated convergence.
  refine tendsto_lintegral_enorm_clm_comp_sub (M := 1) (g := fun _ => Du)
    (fun n => (continuous_inv_sqrt_smul_innerSL (hbpos n)).comp_aestronglyMeasurable
      huV.aestronglyMeasurable)
    hDuV.aestronglyMeasurable (fun n => .of_forall fun x => ?_)
    (.of_forall fun x => tendsto_inv_sqrt_smul_innerSL hb (u x)) hDuV.hasFiniteIntegral.ne ?_
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_smul, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), innerSL_apply_norm, inv_mul_eq_div]
    exact (norm_div_sqrt_add_norm_sq_lt_one (hbpos n) _).le
  · simp_rw [sub_self, eNorm_eq_nnNorm, nnNorm_zero, ENNReal.coe_zero, lintegral_zero]
    exact tendsto_const_nhds

/-- *The weak derivative of the modulus of a complex function.* If real functions {lean}`u` and
{lean}`v` have weak derivatives {lean}`Du` and {lean}`Dv` on {lean}`Ω`, then
$`x \mapsto |u x + i v x|` has weak derivative $`|u + i v|^{-1} (u\, Du + v\, Dv)` on {lean}`Ω`,
which vanishes where $`u + i v` does. This is {name}`TauCeti.HasWeakFDerivOn.norm` for $`\mathbb{C}`
read as a real inner product space. -/
theorem HasWeakFDerivOn.norm_ofReal_add_I_mul {u v : E → ℝ} {Du Dv : E → E →L[ℝ] ℝ}
    (hu : HasWeakFDerivOn μ Ω u Du) (hv : HasWeakFDerivOn μ Ω v Dv) :
    HasWeakFDerivOn μ Ω (fun x ↦ ‖(u x : ℂ) + Complex.I * v x‖) fun x ↦
      ‖(u x : ℂ) + Complex.I * v x‖⁻¹ • (u x • Du x + v x • Dv x) := by
  -- The complex function `u + i v` has weak derivative `Du + i Dv`.
  have hφ : HasWeakFDerivOn μ Ω (fun x ↦ (u x : ℂ) + Complex.I * v x) fun x ↦
      Complex.ofRealCLM.comp (Du x) + (Complex.I • Complex.ofRealCLM).comp (Dv x) := by
    convert (hu.clm_comp Complex.ofRealCLM).add (hv.clm_comp (Complex.I • Complex.ofRealCLM))
      using 1
    funext x
    simp
  convert hφ.norm using 1
  funext x
  ext w
  simp only [smul_add, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_comp, Complex.ofRealCLM_apply,
    coe_innerSL_apply, Complex.inner, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.mul_im]
  ring

end TauCeti
