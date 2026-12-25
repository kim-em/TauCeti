/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Translation
public import TauCeti.MeasureTheory.Integral.Dilation
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Normed.Operator.Mul
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Convolution with an integrable kernel as an operator on $`L^p`

On a measurable additive group $`G` with an s-finite right-invariant measure $`\mu`, for instance an
additive Haar measure on a finite-dimensional real normed space, the classical convolution
$`(k \star f)(x) = \int k(t) \cdot f(x - t) \, d\mu(t)` of $`k \in L^1(\mu; \mathbb{k})`, with
$`\mathbb{k}` real or complex, and $`f \in L^p(\mu; X)` has an integrand
$`t \mapsto k(t) \cdot f(x - t)` that is integrable for almost every $`x`, lies in $`L^p(\mu; X)`
for every $`1 \le p \le \infty`, and its class does not depend on the representatives of $`k` and
$`f`. The first part of the file bundles it as a continuous bilinear map
{forward}`MeasureTheory.Lp.addConvolutionL`, which at $`\mu` and $`p` is a map
$`L^1(\mu; \mathbb{k}) \to_{L[\mathbb{k}]} L^p(\mu; X) \to_{L[\mathbb{k}]} L^p(\mu; X)` of
continuous $`\mathbb{k}`-linear maps of norm at most one, which is Young's inequality. This
includes the endpoint $`p = \infty`, where translation is not continuous on $`L^\infty` and
the translate-integral description below is not available.

Let $`k` be an integrable real function on a finite-dimensional real normed space $`E` with an
additive Haar measure $`\mu`, and let $`1 \le p < \infty`. Convolution with $`k` acts on
$`L^p(\mu; F)` by the $`L^p`-valued Bochner integral

$`f \mapsto \int k(y) \cdot f(\cdot - y) \, d\mu(y)`,

which is an average of translates of $`f`. Taking the integral in $`L^p` rather than pointwise
avoids any choice of representative: translation is a strongly continuous family of linear
isometries of $`L^p` for $`p < \infty`, so the integrand is Bochner integrable as soon as $`k` is.

This file bundles that integral as a continuous linear operator, identifies it almost
everywhere with the classical pointwise convolution, and proves the two facts on which a
convolution semigroup rests:

* *Young's inequality* for an $`L^1` kernel: the operator norm is at most $`\int \|k\|`, that is,
  $`\|k \star f\|_p \le \|k\|_1 \|f\|_p`;
* *associativity*: convolving with $`k_1 \star k_2` is convolving with $`k_2` and then with $`k_1`.

It also proves that the dilations
$`k_{\varepsilon}(y) = \varepsilon^{-d} k(\varepsilon^{-1} \cdot y)` of any integrable kernel, with
$`d` the dimension of $`E`, form an approximate identity:
$`k_{\varepsilon} \star f \to (\int k) \cdot f` in $`L^p` as $`\varepsilon \to 0^+`, with no sign,
normalization or support condition on $`k`. This is proved for real or complex kernels acting on
Banach-valued functions through the $`L^p`-valued integral of translates: after the substitution
$`y = \varepsilon \cdot z` the integrand is $`k(z) \cdot f(\cdot - \varepsilon \cdot z)`, which
tends to $`k(z) \cdot f` and is dominated by $`\|k(z)\| \|f\|_p`. The underlying convergence of
dilated-kernel averages of a bounded function continuous at $`0`,
{name}`TauCeti.tendsto_integral_comp_inv_smul_smul`, is in
{module}`TauCeti.MeasureTheory.Integral.Dilation`.

## Main declarations

* {forward}`MeasureTheory.Lp.addConvolutionL`: convolution
  $`L^1(\mu; \mathbb{k}) \times L^p(\mu; X) \to L^p(\mu; X)` on an additive group, for
  $`1 \le p \le \infty`, as a continuous bilinear map.
* {forward}`MeasureTheory.Lp.coeFn_addConvolutionL`: its values are represented almost everywhere by
  the pointwise convolution $`k \star f`.
* {forward}`MeasureTheory.Lp.norm_addConvolutionL_apply_le`: Young's inequality
  $`\|k \star f\|_p \le \|k\|_1 \|f\|_p`.
* {forward}`MeasureTheory.Lp.compLpL_addConvolutionL`: convolution commutes with postcomposition by
  a continuous linear map between Banach spaces.
* {forward}`TauCeti.addConvolutionL_toL1_eq_integral_smul_translateLp`: for $`p < \infty` and a real
  or complex kernel, {forward}`MeasureTheory.Lp.addConvolutionL` at the $`L^1` class of the kernel
  is the $`L^p`-valued integral $`\int k(y) \cdot f(\cdot - y) \, d\mu(y)` of translates;
  {forward}`TauCeti.convolutionLp_eq_addConvolutionL` is the resulting identification with the
  translate-integral operator {forward}`TauCeti.convolutionLp`.
* {forward}`TauCeti.convolutionLp`: convolution with a real kernel as a continuous linear operator
  on $`L^p`; it is zero when the kernel is not integrable.
* {forward}`TauCeti.convolutionLp_apply`: the defining $`L^p`-valued Bochner integral.
* {forward}`TauCeti.norm_convolutionLp_le`: Young's inequality
  $`\|k \star f\|_p \le \|k\|_1 \|f\|_p`.
* {forward}`TauCeti.convolutionLp_convolution`:
  $`(k_1 \star k_2) \star f = k_1 \star (k_2 \star f)`.
* {forward}`TauCeti.convolutionLp_zero`, {forward}`TauCeti.convolutionLp_add`,
  {forward}`TauCeti.convolutionLp_smul`, {forward}`TauCeti.convolutionLp_neg`,
  {forward}`TauCeti.convolutionLp_sub`: the operator is linear in the integrable kernel, so Young's
  inequality also bounds the distance between two convolution operators by the $`L^1` distance of
  their kernels.
* {forward}`TauCeti.convolutionLp_comp_comm`: convolution operators commute.
* {forward}`MeasureTheory.Lp.addConvolutionL_comm`: scalar L¹ convolution is commutative on additive
  commutative groups.
* {forward}`TauCeti.adjoint_convolutionLp`: on $`L^2`, the adjoint of convolution with $`k` is
  convolution with the reflected kernel $`k(-\cdot)`.
* {forward}`TauCeti.integral_smul_translateLp_ae_eq_convolution`: for a real or complex kernel, the
  $`L^p`-valued integral of translates is represented almost everywhere by the classical pointwise
  convolution $`(k \star f)(x) = \int k(y) \cdot f(x - y) \, d\mu(y)`.
* {forward}`TauCeti.convolutionLp_ae_eq_convolution`: the same representative for the operator
  {forward}`TauCeti.convolutionLp`; {forward}`TauCeti.convolutionLp_ae_eq_convolution_coeFn` is the
  same for an element of $`L^p`.
* {forward}`TauCeti.convolutionLp_nonneg`: convolution with a nonnegative kernel preserves
  positivity.
* {forward}`TauCeti.integral_convolutionLp`: on $`L^1`, $`\int k \star f = (\int k) \cdot \int f`.
* {forward}`MeasureTheory.Integrable.convolution_integrand_restrict`: on a set of finite measure,
  the convolution integrand $`(x, y) \mapsto k(y) \cdot f(x - y)` of an $`L^1` kernel and an $`L^p`
  function is integrable, which justifies local Fubini arguments.
* {forward}`ContinuousLinearMap.map_convolutionLp`: a bounded operator $`L^p \to L^q` that commutes
  with translations commutes with convolutions; {forward}`TauCeti.compLpL_convolutionLp` is the case
  of postcomposition by a continuous linear map between Banach spaces.
* {forward}`ContinuousLinearMap.map_addConvolutionL`: a bounded scalar-linear operator
  $`L^p \to L^q`, with $`p, q < \infty`, that commutes with translations commutes with convolution
  by any scalar L¹ kernel.
* {forward}`TauCeti.tendsto_integral_comp_inv_smul_smul_translateLp`: for an integrable real or
  complex kernel $`k`, the averages $`\int k_{\varepsilon}(y) \cdot f(\cdot - y) \, d\mu(y)`
  converge to $`(\int k) \cdot f` in $`L^p`.
* {forward}`TauCeti.tendsto_addConvolutionL_comp_inv_smul`: for an integrable real or complex
  kernel, $`k_{\varepsilon} \star f \to (\int k) \cdot f` in $`L^p` as $`\varepsilon \to 0^+`, where
  $`k_{\varepsilon} \star f` is {forward}`MeasureTheory.Lp.addConvolutionL` at the $`L^1` class of
  $`k_{\varepsilon}`, and
  {forward}`MeasureTheory.Integrable.norm_addConvolutionL_comp_inv_smul_apply_le` is Young's bound
  $`\|k_{\varepsilon} \star f\|_p \le (\int \|k\|) \|f\|_p`, uniformly in $`\varepsilon`, for every
  $`1 \le p \le \infty`. {forward}`TauCeti.tendsto_eLpNorm_convolution_comp_inv_smul_sub` is the
  same convergence read on functions, for the classical pointwise convolution
  $`k_{\varepsilon} \star f`.
* {forward}`TauCeti.tendsto_convolutionLp_comp_inv_smul`: the same convergence for a real kernel and
  the operator {forward}`TauCeti.convolutionLp`, and
  {forward}`TauCeti.norm_convolutionLp_comp_inv_smul_le` bounds the operator norms of these
  convolutions by $`\int \|k\|`, uniformly in $`\varepsilon`.

## References

* G. B. Folland, _Real Analysis: Modern Techniques and Their Applications_, 2nd ed.,
  Section 8.2; Theorem 8.14 for dilations of an integrable kernel.
* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Theorem 4.15.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces, Volume I_,
  Lemma 1.2.30 (Young's inequality, including the endpoint $`p = \infty` by the authors' errata) and
  Proposition 1.2.32, for Banach-valued functions.
-/

public section

noncomputable section

namespace MeasureTheory.Lp

open ContinuousLinearMap Filter
open scoped Convolution ENNReal

/-! ### Convolution of $`L^1` with $`L^p` on an additive group

On a measurable additive group with an s-finite right-invariant measure, such as an additive Haar
measure on a finite-dimensional real normed space, the convolution
$`(k \star f)(x) = \int k(t) \cdot f(x - t) \, d\mu(t)` of $`k \in L^1(\mu; \mathbb{k})` and
$`f \in L^p(\mu; X)` has an integrand that is integrable at almost every $`x`, and lies in
$`L^p(\mu; X)` for every $`1 \le p \le \infty`
({name}`MeasureTheory.Integrable.ae_convolution_exists_of_memLp` and
{name}`MeasureTheory.Integrable.memLp_convolution`), and its almost-everywhere class does not depend
on the representatives of $`k` and $`f` ({name}`MeasureTheory.convolution_congr`). -/

variable {G X : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd₂ G]
  [MeasurableNeg G] {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]

omit [NormedSpace ℝ X] in
private theorem ae_convolutionExistsAt (k : Lp 𝕜 1 μ) (f : Lp X p μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt (k : G → 𝕜) (f : G → X) x (lsmul 𝕜 𝕜) μ :=
  (L1.integrable_coeFn k).ae_convolution_exists_of_memLp _ (Lp.memLp f) Fact.out

private theorem memLp_convolution (k : Lp 𝕜 1 μ) (f : Lp X p μ) :
    MemLp ((k : G → 𝕜) ⋆[lsmul 𝕜 𝕜, μ] (f : G → X)) p μ :=
  (L1.integrable_coeFn k).memLp_convolution _ (Lp.memLp f) Fact.out

private theorem toLp_convolution_add_left (k₁ k₂ : Lp 𝕜 1 μ) (f : Lp X p μ) :
    (memLp_convolution (k₁ + k₂) f).toLp _ =
      (memLp_convolution k₁ f).toLp _ + (memLp_convolution k₂ f).toLp _ := by
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ ?_
  rw [convolution_congr _ (Lp.coeFn_add k₁ k₂) EventuallyEq.rfl]
  filter_upwards [ae_convolutionExistsAt k₁ f, ae_convolutionExistsAt k₂ f] with x h₁ h₂
  exact h₁.add_distrib h₂

private theorem toLp_convolution_add_right (k : Lp 𝕜 1 μ) (f₁ f₂ : Lp X p μ) :
    (memLp_convolution k (f₁ + f₂)).toLp _ =
      (memLp_convolution k f₁).toLp _ + (memLp_convolution k f₂).toLp _ := by
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ ?_
  rw [convolution_congr _ EventuallyEq.rfl (Lp.coeFn_add f₁ f₂)]
  filter_upwards [ae_convolutionExistsAt k f₁, ae_convolutionExistsAt k f₂] with x h₁ h₂
  exact h₁.distrib_add h₂

variable [SMulCommClass ℝ 𝕜 X]

private theorem toLp_convolution_smul_left (c : 𝕜) (k : Lp 𝕜 1 μ) (f : Lp X p μ) :
    (memLp_convolution (c • k) f).toLp _ = c • (memLp_convolution k f).toLp _ := by
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (EventuallyEq.of_eq ?_)
  rw [convolution_congr _ (Lp.coeFn_smul c k) EventuallyEq.rfl, smul_convolution]

private theorem toLp_convolution_smul_right (c : 𝕜) (k : Lp 𝕜 1 μ) (f : Lp X p μ) :
    (memLp_convolution k (c • f)).toLp _ = c • (memLp_convolution k f).toLp _ := by
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (EventuallyEq.of_eq ?_)
  rw [convolution_congr _ EventuallyEq.rfl (Lp.coeFn_smul c f), convolution_smul]

omit [SMulCommClass ℝ 𝕜 X] in
/-- Young's inequality $`\|k \star f\|_p \le \|k\|_1 \|f\|_p`, in the form needed to bundle the
convolution. -/
private theorem norm_toLp_convolution_le (k : Lp 𝕜 1 μ) (f : Lp X p μ) :
    ‖(memLp_convolution k f).toLp _‖ ≤ 1 * ‖k‖ * ‖f‖ := by
  rw [one_mul, Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top k) (Lp.eLpNorm_ne_top f)) ?_
  calc eLpNorm ((k : G → 𝕜) ⋆[lsmul 𝕜 𝕜, μ] (f : G → X)) p μ
      ≤ ‖(lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X)‖ₑ * eLpNorm k 1 μ * eLpNorm f p μ :=
        eLpNorm_convolution_le _ (Lp.aestronglyMeasurable k) (Lp.aestronglyMeasurable f) Fact.out
    _ ≤ eLpNorm k 1 μ * eLpNorm f p μ := by
        rw [mul_assoc]
        refine mul_le_of_le_one_left' ?_
        simpa [eNorm_eq_nnNorm] using ENNReal.coe_le_coe.2 opNNNorm_lsmul_le

variable (μ p) in
/-- *Convolution of an $`L^1` kernel with an $`L^p` function*, for every $`1 \le p \le \infty`: the
continuous bilinear map $`(k, f) \mapsto k \star f` from $`L^1(\mu; \mathbb{k}) \times L^p(\mu; X)`
to $`L^p(\mu; X)` sending the classes of $`k` and $`f` to the class of
$`x \mapsto \int k(t) \cdot f(x - t) \, d\mu(t)`
({forward}`MeasureTheory.Lp.coeFn_addConvolutionL`). It has norm at most one
({forward}`MeasureTheory.Lp.norm_addConvolutionL_le`), which is *Young's inequality*
$`\|k \star f\|_p \le \|k\|_1 \|f\|_p`.

The kernel may be real or complex and {lean}`X` is any normed space; as for the Bochner integral,
the convolution vanishes unless {lean}`X` is complete. For finite {lean}`p` on a multiplicatively
written locally compact group, the analogous operator, defined as an integral of translates, is
{name (scope := "TauCeti.MeasureTheory.Function.Lp.GroupConvolution")}`MeasureTheory.Lp.convolutionL`.
-/
def addConvolutionL : Lp 𝕜 1 μ →L[𝕜] Lp X p μ →L[𝕜] Lp X p μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun k f ↦ (memLp_convolution k f).toLp _) toLp_convolution_add_left
      toLp_convolution_smul_left toLp_convolution_add_right toLp_convolution_smul_right)
    1 norm_toLp_convolution_le

private theorem addConvolutionL_apply (k : Lp 𝕜 1 μ) (f : Lp X p μ) :
    addConvolutionL μ p k f = (memLp_convolution k f).toLp _ :=
  (rfl)

/-- The convolution $`k \star f` of $`k \in L^1` and $`f \in L^p` is represented almost everywhere
by $`x \mapsto \int k(t) \cdot f(x - t) \, d\mu(t)`. -/
theorem coeFn_addConvolutionL (k : Lp 𝕜 1 μ) (f : Lp X p μ) :
    addConvolutionL μ p k f =ᵐ[μ] (k : G → 𝕜) ⋆[lsmul 𝕜 𝕜, μ] (f : G → X) := by
  rw [addConvolutionL_apply]
  exact MemLp.coeFn_toLp _

/-- The convolution of the classes of an integrable {lean}`k` and of $`f \in L^p` is represented
almost everywhere by $`x \mapsto \int k(t) \cdot f(x - t) \, d\mu(t)`. -/
theorem coeFn_addConvolutionL_toL1_toLp {k : G → 𝕜} (hk : Integrable k μ) {f : G → X}
    (hf : MemLp f p μ) :
    addConvolutionL μ p (hk.toL1 k) (hf.toLp f) =ᵐ[μ] k ⋆[lsmul 𝕜 𝕜, μ] f := by
  rw [← convolution_congr _ hk.coeFn_toL1 hf.coeFn_toLp]
  exact coeFn_addConvolutionL _ _

/-- *Young's inequality* for an $`L^1` kernel: $`\|k \star f\|_p \le \|k\|_1 \|f\|_p`. -/
theorem norm_addConvolutionL_apply_le (k : Lp 𝕜 1 μ) (f : Lp X p μ) :
    ‖addConvolutionL μ p k f‖ ≤ ‖k‖ * ‖f‖ := by
  simpa only [addConvolutionL_apply, one_mul] using norm_toLp_convolution_le k f

/-- Convolution has norm at most one as a bilinear map. -/
theorem norm_addConvolutionL_le : ‖addConvolutionL (𝕜 := 𝕜) (X := X) μ p‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end NontriviallyNormedField

/-- Convolution commutes with postcomposition by a continuous linear map between Banach spaces:
$`T \circ (k \star f) = k \star (T \circ f)`. -/
theorem compLpL_addConvolutionL {𝕜 Y : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]
    [SMulCommClass ℝ 𝕜 X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedSpace 𝕜 Y] [SMulCommClass ℝ 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y) (k : Lp 𝕜 1 μ)
    (f : Lp X p μ) :
    T.compLpL p μ (addConvolutionL μ p k f) = addConvolutionL μ p k (T.compLpL p μ f) := by
  refine Lp.ext ?_
  have hTf : (k : G → 𝕜) ⋆[lsmul 𝕜 𝕜, μ] (T.compLpL p μ f : G → Y) =
      (k : G → 𝕜) ⋆[lsmul 𝕜 𝕜, μ] fun y ↦ T (f y) :=
    convolution_congr _ EventuallyEq.rfl (T.coeFn_compLpL f)
  filter_upwards [T.coeFn_compLpL (addConvolutionL μ p k f), coeFn_addConvolutionL k f,
    coeFn_addConvolutionL k (T.compLpL p μ f), ae_convolutionExistsAt k f] with x h₁ h₂ h₃ hx
  rw [h₁, h₂, h₃, hTf, T.convolution_lsmul_comp_comm hx]

section CommGroup

variable {H 𝕜 : Type*} [AddCommGroup H] [MeasurableSpace H]
  [MeasurableAdd₂ H] [MeasurableNeg H] [NontriviallyNormedField 𝕜]
  [NormedSpace ℝ 𝕜] [SMulCommClass ℝ 𝕜 𝕜]
  {ν : Measure H} [SFinite ν] [ν.IsAddLeftInvariant] [ν.IsNegInvariant]

/-- Scalar L¹ convolution on an additive commutative group is commutative. -/
theorem addConvolutionL_comm (f g : Lp 𝕜 1 ν) :
    addConvolutionL ν 1 f g = addConvolutionL ν 1 g f := by
  apply Lp.ext
  have hsymm : (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜).flip =
      ContinuousLinearMap.lsmul 𝕜 𝕜 := by
    rw [ContinuousLinearMap.lsmul_eq_mul, ContinuousLinearMap.flip_mul]
  filter_upwards [coeFn_addConvolutionL f g, coeFn_addConvolutionL g f] with x hx hy
  rw [hx, hy, convolution_symm _ hsymm]

end CommGroup

end MeasureTheory.Lp

namespace TauCeti

open ContinuousLinearMap _root_.MeasureTheory
open scoped Convolution ENNReal

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

open scoped Classical in
/-- Convolution with a real kernel {lean}`k`, as a continuous linear operator on $`L^p` for
$`p < \infty`: for integrable {lean}`k` it sends $`f` to the $`L^p`-valued Bochner integral
$`\int k(y) \cdot f(\cdot - y) \, d\mu` ({forward}`TauCeti.convolutionLp_apply`). It is defined to
be zero when {lean}`k` is not integrable.

As with {name}`MeasureTheory.integral`, completeness of {lean}`F` is not part of the definition: the
Bochner integral vanishes unless $`L^p(\mu; F)` is complete, so the operator is the advertised
convolution precisely when {lean}`F` is a Banach space. Its norm is at most $`\int \|k\|` in either
case ({forward}`TauCeti.norm_convolutionLp_le`). -/
def convolutionLp (hp : p ≠ ∞) (k : E → ℝ) (μ : Measure E) [μ.IsAddHaarMeasure] :
    Lp F p μ →L[ℝ] Lp F p μ :=
  if hk : Integrable k μ then
    LinearMap.mkContinuous
      { toFun f := ∫ y, k y • μ.translateLp p (-y) f ∂μ
        map_add' f g := by
          simp only [map_add, smul_add]
          exact integral_add (integrable_smul_translateLp hp hk f)
            (integrable_smul_translateLp hp hk g)
        map_smul' c f := by
          simp only [map_smul, smul_comm _ c, integral_smul, RingHom.id_apply] }
      (∫ y, ‖k y‖ ∂μ) fun f ↦ by
        refine (norm_integral_le_of_norm_le (hk.norm.mul_const ‖f‖) (ae_of_all _ fun y ↦ ?_)).trans
          (integral_mul_const _ _).le
        rw [norm_smul, LinearIsometryEquiv.norm_map]
  else 0

/-- The defining $`L^p`-valued Bochner integral of convolution with an integrable kernel. -/
theorem convolutionLp_apply (hp : p ≠ ∞) {k : E → ℝ} (hk : Integrable k μ) (f : Lp F p μ) :
    convolutionLp hp k μ f = ∫ y, k y • μ.translateLp p (-y) f ∂μ := by
  simp only [convolutionLp, hk, ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]

/-- Convolution with a non-integrable kernel is the zero operator by convention. -/
theorem convolutionLp_of_not_integrable (hp : p ≠ ∞) {k : E → ℝ} (hk : ¬Integrable k μ) :
    convolutionLp (F := F) hp k μ = 0 := by
  simp only [convolutionLp, hk, ↓reduceDIte]

/-- *Young's inequality* for convolution with an integrable kernel:
$`\|k \star f\|_p \le \|k\|_1 \|f\|_p` for $`1 \le p < \infty`, as a bound on the operator norm. -/
theorem norm_convolutionLp_le (hp : p ≠ ∞) (k : E → ℝ) :
    ‖convolutionLp (F := F) hp k μ‖ ≤ ∫ y, ‖k y‖ ∂μ := by
  by_cases hk : Integrable k μ
  · simp only [convolutionLp, hk, ↓reduceDIte]
    exact LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _
  · rw [convolutionLp_of_not_integrable hp hk, norm_zero]
    exact integral_nonneg fun _ ↦ norm_nonneg _

/-- Convolution on $`L^p` is additive in the integrable kernel. -/
theorem convolutionLp_add (hp : p ≠ ∞) {k₁ k₂ : E → ℝ} (hk₁ : Integrable k₁ μ)
    (hk₂ : Integrable k₂ μ) :
    convolutionLp (F := F) hp (k₁ + k₂) μ = convolutionLp hp k₁ μ + convolutionLp hp k₂ μ := by
  ext1 f
  rw [add_apply, convolutionLp_apply hp (hk₁.add hk₂), convolutionLp_apply hp hk₁,
    convolutionLp_apply hp hk₂, ← integral_add (integrable_smul_translateLp hp hk₁ f)
      (integrable_smul_translateLp hp hk₂ f)]
  simp only [Pi.add_apply, add_smul]

/-- Convolution on $`L^p` with the zero kernel is the zero operator. -/
@[simp]
theorem convolutionLp_zero (hp : p ≠ ∞) : convolutionLp (F := F) hp (0 : E → ℝ) μ = 0 := by
  ext1 f
  simp [convolutionLp_apply hp (integrable_zero E ℝ μ)]

/-- Convolution on $`L^p` is homogeneous in the kernel. -/
@[simp]
theorem convolutionLp_smul (hp : p ≠ ∞) (c : ℝ) (k : E → ℝ) :
    convolutionLp (F := F) hp (c • k) μ = c • convolutionLp hp k μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · ext1 f
    simp
  by_cases hk : Integrable k μ
  · ext1 f
    rw [smul_apply, convolutionLp_apply hp (hk.smul c), convolutionLp_apply hp hk,
      ← integral_smul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
  · have hck : ¬Integrable (c • k) μ := by rwa [integrable_smul_iff hc]
    rw [convolutionLp_of_not_integrable hp hk, convolutionLp_of_not_integrable hp hck]
    exact (smul_zero (A := Lp F p μ →L[ℝ] Lp F p μ) c).symm

/-- Convolution on $`L^p` with the negated kernel is the negated operator. -/
@[simp]
theorem convolutionLp_neg (hp : p ≠ ∞) (k : E → ℝ) :
    convolutionLp (F := F) hp (-k) μ = -convolutionLp hp k μ := by
  rw [← neg_one_smul ℝ k, convolutionLp_smul]
  ext1 f
  simp

/-- Convolution on $`L^p` turns differences of integrable kernels into differences of operators. -/
theorem convolutionLp_sub (hp : p ≠ ∞) {k₁ k₂ : E → ℝ} (hk₁ : Integrable k₁ μ)
    (hk₂ : Integrable k₂ μ) :
    convolutionLp (F := F) hp (k₁ - k₂) μ = convolutionLp hp k₁ μ - convolutionLp hp k₂ μ := by
  rw [sub_eq_add_neg, convolutionLp_add hp hk₁ hk₂.neg, convolutionLp_neg, ← sub_eq_add_neg]

/-- *Associativity of convolution on $`L^p`.* For integrable kernels {lean}`k₁` and {lean}`k₂`,
convolving an $`L^p` function with $`k_1 \star k_2` is convolving it with {lean}`k₂` and then with
{lean}`k₁`. -/
theorem convolutionLp_convolution [CompleteSpace F] (hp : p ≠ ∞) {k₁ k₂ : E → ℝ}
    (hk₁ : Integrable k₁ μ) (hk₂ : Integrable k₂ μ) :
    convolutionLp (F := F) hp (k₁ ⋆[lsmul ℝ ℝ, μ] k₂) μ =
      (convolutionLp hp k₁ μ).comp (convolutionLp hp k₂ μ) := by
  ext1 f
  set τ : E → Lp F p μ := fun y ↦ μ.translateLp p (-y) f with hτ
  have hτc : Continuous τ := (Measure.continuous_translateLp hp f).comp continuous_neg
  -- The integrand `(w, y) ↦ k₁(y) k₂(w - y) • f(· - w)` is integrable on `E × E`.
  have hint : Integrable (Function.uncurry fun w y ↦ (k₁ y * k₂ (w - y)) • τ w) (μ.prod μ) := by
    have hconv := hk₁.convolution_integrand (lsmul ℝ ℝ) hk₂
    simp only [lsmul_apply, smul_eq_mul] at hconv
    exact hconv.smul_of_top_left <| memLp_top_of_bound
      (hτc.comp continuous_fst).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun _ ↦ (LinearIsometryEquiv.norm_map _ f).le)
  rw [convolutionLp_apply hp (hk₁.integrable_convolution (lsmul ℝ ℝ) hk₂), comp_apply,
    convolutionLp_apply hp hk₂, convolutionLp_apply hp hk₁]
  calc ∫ w, (k₁ ⋆[lsmul ℝ ℝ, μ] k₂) w • τ w ∂μ
      = ∫ w, ∫ y, (k₁ y * k₂ (w - y)) • τ w ∂μ ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        simp only [convolution_lsmul, smul_eq_mul, integral_smul_const]
    _ = ∫ y, ∫ w, (k₁ y * k₂ (w - y)) • τ w ∂μ ∂μ := integral_integral_swap hint
    _ = ∫ y, k₁ y • μ.translateLp p (-y) (∫ z, k₂ z • τ z ∂μ) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        -- Substitute `w = z + y` and pull the translation and `k₁ y` inside the inner integral.
        refine (integral_add_right_eq_self (μ := μ)
          (fun w ↦ (k₁ y * k₂ (w - y)) • τ w) y).symm.trans ?_
        beta_reduce
        rw [← LinearIsometryEquiv.coe_toLinearIsometry, ← LinearIsometry.integral_comp_comm,
          ← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [hτ, LinearIsometryEquiv.coe_toLinearIsometry, map_smul, smul_smul]
        rw [add_sub_cancel_right, ← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add,
          neg_add, add_comm (-z) (-y)]

/-- Convolution operators commute: $`k_1 \star (k_2 \star f) = k_2 \star (k_1 \star f)`. Both sides
vanish when either kernel is not integrable. -/
theorem convolutionLp_comp_comm [CompleteSpace F] (hp : p ≠ ∞) (k₁ k₂ : E → ℝ) :
    (convolutionLp (F := F) hp k₁ μ).comp (convolutionLp hp k₂ μ) =
      (convolutionLp hp k₂ μ).comp (convolutionLp hp k₁ μ) := by
  by_cases hk₁ : Integrable k₁ μ
  swap
  · simp [convolutionLp_of_not_integrable hp hk₁]
  by_cases hk₂ : Integrable k₂ μ
  swap
  · simp [convolutionLp_of_not_integrable hp hk₂]
  have hL : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
    ext
    simp
  rw [← convolutionLp_convolution hp hk₁ hk₂, ← convolutionLp_convolution hp hk₂ hk₁,
    convolution_symm _ hL]

/-- *The adjoint of a convolution operator.* On $`L^2`, with values in a real Hilbert space, the
adjoint of convolution with a real kernel {lean}`k` is convolution with the reflected kernel
$`k(-\cdot)`. In particular, convolution with an even kernel is self-adjoint. Both sides vanish when
{lean}`k` is not integrable. -/
theorem adjoint_convolutionLp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (k : E → ℝ) :
    adjoint (convolutionLp (F := H) (p := 2) ENNReal.ofNat_ne_top k μ) =
      convolutionLp (p := 2) ENNReal.ofNat_ne_top (fun y ↦ k (-y)) μ := by
  by_cases hk : Integrable k μ
  swap
  · rw [convolutionLp_of_not_integrable _ hk,
      convolutionLp_of_not_integrable _ fun h ↦ hk (by simpa using h.comp_neg), map_zero]
  refine ((eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [convolutionLp_apply _ hk, convolutionLp_apply _ hk.comp_neg, real_inner_comm,
    ← integral_inner (integrable_smul_translateLp ENNReal.ofNat_ne_top hk.comp_neg f),
    ← integral_inner (integrable_smul_translateLp ENNReal.ofNat_ne_top hk g),
    ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  -- The adjoint of translation by `y` is translation by `-y`.
  simp only [neg_neg, real_inner_smul_right]
  rw [real_inner_comm, ← Measure.translateLp_symm, LinearIsometryEquiv.inner_map_eq_flip]

/-- On a set {lean}`s` of finite measure, the convolution integrand
$`(x, y) \mapsto k(y) \cdot f(x - y)` of an integrable kernel {lean}`k` and an $`L^p` function
{lean}`f` is integrable: $`\int_s \|f(x - y)\| dx` is bounded uniformly in $`y` by the $`L^p` norm
of {lean}`f` times a constant depending only on {lean}`s` and {lean}`p`. The kernel may be real or
complex. -/
theorem _root_.MeasureTheory.Integrable.convolution_integrand_restrict {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] {k : E → 𝕜} (hk : Integrable k μ) {f : E → F}
    (hf : MemLp f p μ) {s : Set E} (hμs : μ s < ∞) :
    Integrable (Function.uncurry fun x y ↦ k y • f (x - y)) ((μ.restrict s).prod μ) := by
  have _ : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x y ↦ k y • f (x - y))
      ((μ.restrict s).prod μ) :=
    (hk.aestronglyMeasurable.convolution_integrand (lsmul 𝕜 𝕜) hf.aestronglyMeasurable).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  -- The restriction to `s` of a translate of `f`, as an `L¹(s)` class, has norm at most `C`.
  set R := Set.LpToL1RestrictCLM (𝕜 := ℝ) (F := F) (p := p) s hμs
  have hbound (y : E) : ∫ x in s, ‖f (x - y)‖ ∂μ ≤ ‖R‖ * ‖hf.toLp f‖ := by
    calc ∫ x in s, ‖f (x - y)‖ ∂μ = ‖R (μ.translateLp p (-y) (hf.toLp f))‖ := by
          rw [L1.norm_eq_integral_norm]
          refine integral_congr_ae ?_
          filter_upwards [Set.LpToL1RestrictCLM_coeFn (𝕜 := ℝ) s hμs
            (μ.translateLp p (-y) (hf.toLp f)),
            ae_restrict_of_ae (hf.coeFn_translateLp_toLp (-y))] with x hx hx'
          rw [hx, hx', sub_eq_add_neg]
      _ ≤ ‖R‖ * ‖hf.toLp f‖ := by
          rw [← LinearIsometryEquiv.norm_map (μ.translateLp p (-y)) (hf.toLp f)]
          exact R.le_opNorm _
  refine (integrable_prod_iff' hmeas).2 ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
  · exact (((hf.comp_measurePreserving (measurePreserving_sub_right μ y)).restrict s).integrable
      Fact.out).smul (k y)
  · refine (hk.norm.mul_const (‖R‖ * ‖hf.toLp f‖)).mono' hmeas.prod_swap.norm.integral_prod_right'
      (ae_of_all _ fun y ↦ ?_)
    simp only [Function.uncurry_apply_pair, norm_smul, integral_const_mul]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hbound y) (norm_nonneg _)

/-- *The pointwise representative of an average of translates.* For an integrable real or complex
kernel {lean}`k` and $`f \in L^p`, $`p < \infty`, the $`L^p`-valued Bochner integral
$`\int k(y) \cdot f(\cdot - y) \, d\mu(y)` is represented almost everywhere by the classical
convolution $`(k \star f)(x) = \int k(y) \cdot f(x - y) \, d\mu(y)`. -/
theorem integral_smul_translateLp_ae_eq_convolution {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] (hp : p ≠ ∞) {k : E → 𝕜}
    (hk : Integrable k μ) {f : E → F} (hf : MemLp f p μ) :
    ∫ y, k y • μ.translateLp p (-y) (hf.toLp f) ∂μ =ᵐ[μ] k ⋆[lsmul 𝕜 𝕜, μ] f := by
  by_cases hF : CompleteSpace F
  swap
  -- For incomplete `F` both sides vanish: `Lᵖ(μ; F)` is incomplete too unless it is trivial.
  · have h₀ : (∫ y, k y • μ.translateLp p (-y) (hf.toLp f) ∂μ : Lp F p μ) = 0 := by
      by_cases hL : CompleteSpace (Lp F p μ)
      · have : Subsingleton (Lp F p μ) := not_nontrivial_iff_subsingleton.1 fun _ ↦
          hF (completeSpace_of_completeSpace_Lp F p μ)
        exact Subsingleton.elim _ _
      · exact integral_of_not_completeSpace hL
    filter_upwards [Lp.coeFn_zero F p μ] with x hx
    rw [h₀, hx, Pi.zero_apply, convolution_def, integral_of_not_completeSpace hF]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hμs ↦ ?_) (fun s _ hμs ↦ ?_) fun s _ hμs ↦ ?_
  · have _ : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
    exact ((Lp.memLp _).restrict s).integrable Fact.out
  · have h := (hk.convolution_integrand_restrict hf hμs).integral_prod_left
    simp only [Function.uncurry_apply_pair] at h
    exact h.congr (ae_of_all _ fun x ↦ convolution_lsmul.symm)
  -- Integrate over `s` inside the `Lᵖ`-valued integral, then exchange the two integrals.
  set S := Set.setIntegralLp (𝕜 := ℝ) (F := F) (p := p) s hμs
  calc ∫ x in s, (∫ y, k y • μ.translateLp p (-y) (hf.toLp f) ∂μ : Lp F p μ) x ∂μ
      = S (∫ y, k y • μ.translateLp p (-y) (hf.toLp f) ∂μ) :=
        (Set.setIntegralLp_apply s hμs _).symm
    _ = ∫ y, ∫ x in s, k y • f (x - y) ∂μ ∂μ := by
        rw [← S.integral_comp_comm (integrable_smul_translateLp hp hk _)]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [Set.setIntegralLp_apply]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [Lp.coeFn_smul (k y) (μ.translateLp p (-y) (hf.toLp f)),
          hf.coeFn_translateLp_toLp (-y)] with x h₁ h₂
        rw [h₁, Pi.smul_apply, h₂, sub_eq_add_neg]
    _ = ∫ x in s, (k ⋆[lsmul 𝕜 𝕜, μ] f) x ∂μ := by
        rw [← integral_integral_swap (hk.convolution_integrand_restrict hf hμs)]
        simp only [convolution_lsmul]

/-- *The pointwise representative of {name}`convolutionLp`.* For an integrable kernel {lean}`k` and
$`f \in L^p`, the $`L^p` class {lean}`convolutionLp hp k μ (hf.toLp f)` is represented almost
everywhere by the classical convolution $`(k \star f)(x) = \int k(y) \cdot f(x - y) \, d\mu(y)`. -/
theorem convolutionLp_ae_eq_convolution (hp : p ≠ ∞) {k : E → ℝ}
    (hk : Integrable k μ) {f : E → F} (hf : MemLp f p μ) :
    convolutionLp hp k μ (hf.toLp f) =ᵐ[μ] k ⋆[lsmul ℝ ℝ, μ] f := by
  rw [convolutionLp_apply hp hk]
  exact integral_smul_translateLp_ae_eq_convolution hp hk hf

/-- The pointwise representative of {name}`convolutionLp` applied to an element {lean}`f` of $`L^p`:
the class {lean}`convolutionLp hp k μ f` is represented almost everywhere by $`k \star f`, for
integrable {lean}`k`. -/
theorem convolutionLp_ae_eq_convolution_coeFn (hp : p ≠ ∞) {k : E → ℝ}
    (hk : Integrable k μ) (f : Lp F p μ) :
    convolutionLp hp k μ f =ᵐ[μ] k ⋆[lsmul ℝ ℝ, μ] (f : E → F) := by
  simpa only [Lp.toLp_coeFn] using convolutionLp_ae_eq_convolution hp hk (Lp.memLp f)

/-- *Convolution as an average of translates.* For $`p < \infty` and an integrable real or complex
kernel {lean}`k`, the convolution {name}`MeasureTheory.Lp.addConvolutionL` of the $`L^1` class of
{lean}`k` with $`f \in L^p` is the $`L^p`-valued Bochner integral
$`\int k(y) \cdot f(\cdot - y) \, d\mu(y)`. -/
theorem addConvolutionL_toL1_eq_integral_smul_translateLp {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (hp : p ≠ ∞) {k : E → 𝕜} (hk : Integrable k μ) (f : Lp F p μ) :
    Lp.addConvolutionL μ p (hk.toL1 k) f = ∫ y, k y • μ.translateLp p (-y) f ∂μ :=
  Lp.ext <| by
    simpa only [Lp.toLp_coeFn] using (Lp.coeFn_addConvolutionL_toL1_toLp hk (Lp.memLp f)).trans
      (integral_smul_translateLp_ae_eq_convolution hp hk (Lp.memLp f)).symm

/-- A bounded scalar-linear operator commuting with translations commutes with convolution
by every scalar $`L^1` kernel. Both exponents are finite. -/
theorem _root_.ContinuousLinearMap.map_addConvolutionL {𝕜 G : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
    [SMulCommClass ℝ 𝕜 G] [CompleteSpace G] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (T : Lp F p μ →L[𝕜] Lp G q μ)
    (hT : ∀ a f, T (μ.translateLp p a f) = μ.translateLp q a (T f))
    (hp : p ≠ ∞) (hq : q ≠ ∞) (k : Lp 𝕜 1 μ) (f : Lp F p μ) :
    T (Lp.addConvolutionL μ p k f) = Lp.addConvolutionL μ q k (T f) := by
  have hk := L1.integrable_coeFn k
  rw [← Integrable.toL1_coeFn k hk, addConvolutionL_toL1_eq_integral_smul_translateLp hp hk,
    addConvolutionL_toL1_eq_integral_smul_translateLp hq hk,
    ← integral_comp_comm_of_addMonoidHomClass T (integrable_smul_translateLp hp hk f)]
  simp only [map_smul, hT]

/-- For a real kernel and $`p < \infty`, convolution with {lean}`k` is the bilinear convolution
{name}`MeasureTheory.Lp.addConvolutionL` with the $`L^1` class of {lean}`k`. -/
theorem convolutionLp_eq_addConvolutionL (hp : p ≠ ∞) {k : E → ℝ}
    (hk : Integrable k μ) (f : Lp F p μ) :
    convolutionLp hp k μ f = Lp.addConvolutionL μ p (hk.toL1 k) f := by
  rw [convolutionLp_apply hp hk, addConvolutionL_toL1_eq_integral_smul_translateLp hp hk]

/-- *Convolution with a nonnegative kernel preserves positivity*: if $`k \ge 0` almost everywhere
and $`f \in L^p` is nonnegative, then so is $`k \star f`. -/
theorem convolutionLp_nonneg (hp : p ≠ ∞) {k : E → ℝ} (hk : 0 ≤ᵐ[μ] k) {f : Lp ℝ p μ}
    (hf : 0 ≤ f) : 0 ≤ convolutionLp hp k μ f := by
  by_cases hki : Integrable k μ
  · have h := convolutionLp_ae_eq_convolution_coeFn hp hki f
    rw [← Lp.coeFn_nonneg] at hf ⊢
    filter_upwards [h] with x hx
    rw [hx, convolution_lsmul]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hk, (quasiMeasurePreserving_sub_left μ x).ae hf] with y hky hfy
    exact smul_nonneg hky hfy
  · rw [convolutionLp_of_not_integrable hp hki, _root_.zero_apply]

/-- *Convolution multiplies integrals*: for $`f \in L^1`, $`\int k \star f = (\int k) \cdot \int f`.
Both sides vanish when {lean}`k` is not integrable. -/
theorem integral_convolutionLp [CompleteSpace F] (k : E → ℝ) (f : Lp F 1 μ) :
    ∫ x, convolutionLp ENNReal.one_ne_top k μ f x ∂μ = (∫ x, k x ∂μ) • ∫ x, f x ∂μ := by
  by_cases hk : Integrable k μ
  · rw [integral_congr_ae (convolutionLp_ae_eq_convolution_coeFn ENNReal.one_ne_top hk f),
      integral_convolution _ hk (L1.integrable_coeFn f), lsmul_apply]
  · rw [convolutionLp_of_not_integrable ENNReal.one_ne_top hk, integral_undef hk, zero_smul,
      _root_.zero_apply, integral_congr_ae (Lp.coeFn_zero F 1 μ)]
    exact integral_zero E F

/-- *Bounded operators that commute with translations commute with convolutions:* if
$`T : L^p \to L^q` satisfies $`T (f(\cdot + a)) = (T f)(\cdot + a)` for every $`a`, then
$`T(k \star f) = k \star T(f)` for every kernel {lean}`k`. Both sides vanish when {lean}`k` is not
integrable. -/
theorem _root_.ContinuousLinearMap.map_convolutionLp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace F] [CompleteSpace G] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (T : Lp F p μ →L[ℝ] Lp G q μ)
    (hT : ∀ a f, T (μ.translateLp p a f) = μ.translateLp q a (T f)) (hp : p ≠ ∞) (hq : q ≠ ∞)
    (k : E → ℝ) (f : Lp F p μ) :
    T (convolutionLp hp k μ f) = convolutionLp hq k μ (T f) := by
  by_cases hk : Integrable k μ
  · rw [convolutionLp_eq_addConvolutionL hp hk, convolutionLp_eq_addConvolutionL hq hk]
    exact T.map_addConvolutionL hT hp hq _ f
  · simp only [convolutionLp_of_not_integrable _ hk, _root_.zero_apply, map_zero]

/-- Convolution commutes with postcomposition by a continuous linear map between Banach spaces:
$`L \circ (k \star f) = k \star (L \circ f)`. -/
theorem compLpL_convolutionLp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace F] [CompleteSpace G] (hp : p ≠ ∞) (k : E → ℝ) (L : F →L[ℝ] G)
    (f : Lp F p μ) :
    L.compLpL p μ (convolutionLp hp k μ f) = convolutionLp hp k μ (L.compLpL p μ f) :=
  (L.compLpL p μ).map_convolutionLp L.compLpL_translateLp hp hp k f

open Filter Module
open scoped Topology

/-! ### Dilations of an integrable kernel

For $`\varepsilon > 0` the dilation
$`k_{\varepsilon}(y) = \varepsilon^{-d} k(\varepsilon^{-1} \cdot y)` of a kernel $`k`, where $`d` is
the dimension of $`E`, has the same integral as $`k`. The averages of a bounded function $`g`
continuous at $`0` against $`k_{\varepsilon}` converge to $`(\int k) \cdot g(0)` as
$`\varepsilon \to 0^+` ({name}`TauCeti.tendsto_integral_comp_inv_smul_smul`). No sign, normalization
or support condition on $`k` is needed, and the kernel may be real or complex. Applied to the
translates $`y \mapsto f(\cdot - y)` of an $`L^p` function, this is the $`L^p` convergence of the
dilated convolutions $`k_{\varepsilon} \star f` to $`(\int k) \cdot f`. -/

section Dilation

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  [IsScalarTower ℝ 𝕜 V]

/-- *Dilations of an integrable kernel act as an approximate identity on $`L^p`.* For an integrable
real or complex kernel {lean}`k`, $`1 \le p < \infty` and $`f \in L^p(\mu; V)` with {lean}`V` a
Banach space, the averages $`\int k_{\varepsilon}(y) \cdot f(\cdot - y) \, d\mu(y)` of the
translates of {lean}`f` against the dilations
$`k_{\varepsilon}(y) = \varepsilon^{-d} k(\varepsilon^{-1} \cdot y)` converge to $`(\int k) \cdot f`
in $`L^p` as $`\varepsilon \to 0^+`. -/
theorem tendsto_integral_comp_inv_smul_smul_translateLp [CompleteSpace V] (hp : p ≠ ∞)
    {k : E → 𝕜} (hk : Integrable k μ) (f : Lp V p μ) :
    Tendsto (fun ε : ℝ ↦
        ∫ y, ((ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) • μ.translateLp p (-y) f ∂μ)
      (𝓝[>] 0) (𝓝 ((∫ y, k y ∂μ) • f)) := by
  have hτ : Continuous fun y : E ↦ μ.translateLp p (-y) f :=
    (Measure.continuous_translateLp hp f).comp continuous_neg
  simpa only [neg_zero, Measure.translateLp_zero] using
    tendsto_integral_comp_inv_smul_smul hk hτ.aestronglyMeasurable
      (ae_of_all _ fun y ↦ (LinearIsometryEquiv.norm_map _ f).le) hτ.continuousAt

/-- *Dilations of an integrable kernel form an approximate identity for convolution*, for real and
complex kernels. For an integrable kernel $`k : E \to \mathbb{k}`, $`1 \le p < \infty` and
$`f \in L^p(\mu; V)` with {lean}`V` a Banach space, the convolutions $`k_{\varepsilon} \star f` of
{lean}`f` with the $`L^1` classes of the dilations
$`k_{\varepsilon}(y) = \varepsilon^{-d} k(\varepsilon^{-1} \cdot y)` converge to $`(\int k) \cdot f`
in $`L^p` as $`\varepsilon \to 0^+`. -/
theorem tendsto_addConvolutionL_comp_inv_smul [CompleteSpace V] (hp : p ≠ ∞) {k : E → 𝕜}
    (hk : Integrable k μ) (f : Lp V p μ) :
    Tendsto (fun ε : ℝ ↦
        Lp.addConvolutionL μ p ((hk.inv_pow_finrank_smul_comp_inv_smul ε).toL1 _) f)
      (𝓝[>] 0) (𝓝 ((∫ y, k y ∂μ) • f)) :=
  (tendsto_integral_comp_inv_smul_smul_translateLp hp hk f).congr fun _ ↦
    (addConvolutionL_toL1_eq_integral_smul_translateLp hp _ f).symm

/-- *Convolutions with dilations of an integrable kernel converge to $`(\int k) \cdot f`*, read on
functions. Let {lean}`μ` be an additive Haar measure on the finite-dimensional real normed space
{lean}`E`. For an integrable real or complex kernel {lean}`k`, $`1 \le p < \infty` and
$`f \in L^p(\mu; V)` with {lean}`V` a Banach space, the classical convolutions
$`k_{\varepsilon} \star f` of {lean}`f` with the dilations
$`k_{\varepsilon}(y) = \varepsilon^{-d} k(\varepsilon^{-1} \cdot y)` converge to $`(\int k) \cdot f`
in $`L^p` as $`\varepsilon \to 0^+`; for a kernel of integral one, this limit is {lean}`f`. -/
theorem tendsto_eLpNorm_convolution_comp_inv_smul_sub [CompleteSpace V] (hp : p ≠ ∞) {k : E → 𝕜}
    (hk : Integrable k μ) {f : E → V} (hf : MemLp f p μ) :
    Tendsto (fun ε : ℝ ↦ eLpNorm ((fun y ↦ (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f -
      (∫ y, k y ∂μ) • f) p μ) (𝓝[>] 0) (𝓝 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
    (tendsto_addConvolutionL_comp_inv_smul hp hk (hf.toLp f))).congr fun ε ↦ eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_addConvolutionL_toL1_toLp (hk.inv_pow_finrank_smul_comp_inv_smul ε) hf,
    Lp.coeFn_smul (∫ y, k y ∂μ) (hf.toLp f), hf.coeFn_toLp] with x h₁ h₂ h₃
  rw [Pi.sub_apply, Pi.sub_apply, h₁, h₂, Pi.smul_apply, Pi.smul_apply, h₃]

end Dilation

/-- *Young's inequality for dilated kernels*, for real and complex kernels and every
$`1 \le p \le \infty`: the convolution of $`f \in L^p` with the dilation
$`k_{\varepsilon}(y) = \varepsilon^{-d} k(\varepsilon^{-1} \cdot y)` of an integrable kernel
satisfies $`\|k_{\varepsilon} \star f\|_p \le (\int \|k\|) \|f\|_p`, uniformly in {lean}`ε`. -/
theorem _root_.MeasureTheory.Integrable.norm_addConvolutionL_comp_inv_smul_apply_le {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {k : E → 𝕜} (hk : Integrable k μ)
    (ε : ℝ) (f : Lp F p μ) :
    ‖Lp.addConvolutionL μ p ((hk.inv_pow_finrank_smul_comp_inv_smul ε).toL1 _) f‖ ≤
      (∫ y, ‖k y‖ ∂μ) * ‖f‖ := by
  refine (Lp.norm_addConvolutionL_apply_le _ f).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
  rw [L1.norm_of_fun_eq_integral_norm]
  exact integral_norm_inv_pow_finrank_smul_comp_inv_smul_le k ε

/-- *Dilations of an integrable kernel form an approximate identity for convolution.* For an
integrable real kernel {lean}`k`, $`1 \le p < \infty` and $`f \in L^p(\mu; F)` with {lean}`F` a
Banach space, convolution with the dilations
$`k_{\varepsilon}(y) = \varepsilon^{-d} k(\varepsilon^{-1} \cdot y)` converges strongly:
$`k_{\varepsilon} \star f \to (\int k) \cdot f` in $`L^p` as $`\varepsilon \to 0^+`. -/
theorem tendsto_convolutionLp_comp_inv_smul [CompleteSpace F] (hp : p ≠ ∞) {k : E → ℝ}
    (hk : Integrable k μ) (f : Lp F p μ) :
    Tendsto (fun ε : ℝ ↦ convolutionLp hp (fun y ↦ (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) μ f)
      (𝓝[>] 0) (𝓝 ((∫ y, k y ∂μ) • f)) :=
  (tendsto_integral_comp_inv_smul_smul_translateLp hp hk f).congr fun ε ↦
    (convolutionLp_apply hp (hk.inv_pow_finrank_smul_comp_inv_smul ε) f).symm

/-- *Young's inequality for dilated kernels.* At every real scale {lean}`ε`, convolution with the
dilation $`\varepsilon^{-d} k(\varepsilon^{-1} \cdot \cdot)` of a real kernel {lean}`k` has operator
norm at most $`\int \|k\|`, uniformly in {lean}`ε`. -/
theorem norm_convolutionLp_comp_inv_smul_le (hp : p ≠ ∞) (k : E → ℝ) (ε : ℝ) :
    ‖convolutionLp (F := F) hp (fun y ↦ (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) μ‖ ≤
      ∫ y, ‖k y‖ ∂μ :=
  (norm_convolutionLp_le hp _).trans (integral_norm_inv_pow_finrank_smul_comp_inv_smul_le k ε)

end TauCeti
