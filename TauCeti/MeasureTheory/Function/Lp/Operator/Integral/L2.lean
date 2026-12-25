/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.L2.Product
public import TauCeti.MeasureTheory.Function.Lp.CountBasis
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.CompLp
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral operators with square-integrable kernels

Let $`\mu` and $`\nu` be measures on $`\alpha` and $`\beta`, with $`\nu` s-finite, and scalars
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`. A kernel $`K \in L^2(\mu \otimes \nu)` defines the
integral operator

$`T_K f = \left(x \mapsto \int K(x, y) f(y) \, d\nu(y)\right) : L^2(\nu) \to L^2(\mu)`.

For almost every $`x` the section $`K (x, \cdot)` is square integrable, so by the Cauchy–Schwarz
inequality the integral converges and $`|T_K f(x)| \le \|K(x, \cdot)\|_2 \|f\|_2`. Integrating in
$`x` gives $`\|T_K f\|_2 \le \|K\|_2 \|f\|_2`, so $`K \mapsto T_K` is a bounded bilinear map
{forward}`TauCeti.integralOperatorL2`, continuous linear from $`L^2(\mu \otimes \nu)` to the
continuous linear maps $`L^2(\nu) \to L^2(\mu)`. For a fixed kernel the operator is
{name}`TauCeti.integralOperatorLpOfBound`, the constructor shared with Schur's test.

The Hilbert–Schmidt norm of $`T_K` is computed in
{module -checked}`TauCeti.MeasureTheory.Function.Lp.Operator.Integral.HilbertSchmidt`.

## Main declarations

* {forward}`TauCeti.eLpNorm_integral_mul_le`, {forward}`TauCeti.memLp_integral_mul`,
  {forward}`TauCeti.ae_integrable_kernel_mul`: for square-integrable functions $`K` on
  $`\alpha \times \beta` and $`f` on $`\beta`, the integral
  $`x \mapsto \int K(x, y) f(y) \, d\nu(y)` converges almost everywhere and is square integrable
  with $`L^2` norm at most $`\|K\|_2 \|f\|_2`.
* {forward}`TauCeti.integralOperatorL2`: the integral operator of a kernel in
  $`L^2(\mu \otimes \nu)`, as a bounded bilinear map.
* {forward}`TauCeti.coeFn_integralOperatorL2`: the operator computes
  $`x \mapsto \int K(x, y) f(y) \, d\nu(y)` almost everywhere.
* {forward}`TauCeti.integralOperatorL2_eq_iff`: $`T_K f` is the unique $`L^2` class agreeing almost
  everywhere with $`x \mapsto \int K(x, y) f(y) \, d\nu(y)`.
* {forward}`TauCeti.inner_integralOperatorL2`:
  $`\langle h, T_K f \rangle = \langle h \otimes \operatorname{star}(f), K \rangle`.
* {forward}`TauCeti.inner_indicatorConstLp_integralOperatorL2`: for measurable sets $`s`, $`t` of
  finite measure, $`\langle 1_s, T_K 1_t \rangle = \int_{s \times t} K`.
* {forward}`TauCeti.inner_countHilbertBasis_integralOperatorL2`: for counting measures, the matrix
  coefficients of $`T_K` in the point-mass bases are the values of the kernel,
  $`\langle \delta_i, T_K \delta_j \rangle = K(i, j)`.
* {forward}`TauCeti.integralOperatorL2_prodMul_star`: the kernel $`w \otimes \operatorname{star}(u)`
  gives the rank-one operator {name}`InnerProductSpace.rankOne` applied to 𝕜, $`w` and $`u`, which
  is $`\langle u, \cdot \rangle \cdot w`.
* {forward}`TauCeti.star_integralOperatorL2_star`: conjugating $`T_K` by pointwise conjugation gives
  $`T_{\operatorname{star}(K)}`.
* {forward}`MeasureTheory.Lp.swapKernel`: the flipped kernel $`(y, x) \mapsto K (x, y)` of a class
  in $`L^p(\mu \otimes \nu)` ({forward}`MeasureTheory.Lp.swapKernel_eq_compMeasurePreserving`,
  {forward}`MeasureTheory.Lp.coeFn_swapKernel`), a linear
  ({forward}`MeasureTheory.Lp.swapKernel_add`, {forward}`MeasureTheory.Lp.swapKernel_smul`)
  involution ({forward}`MeasureTheory.Lp.swapKernel_swapKernel`) commuting with conjugation
  ({forward}`MeasureTheory.Lp.swapKernel_star`) and preserving norms
  ({forward}`MeasureTheory.Lp.norm_swapKernel`).
* {forward}`TauCeti.adjointKernel`, {forward}`TauCeti.adjoint_integralOperatorL2`: the conjugate
  transpose $`K^\star(x, y) = \overline{K(y, x)}` of a class in $`L^p(\nu \otimes \mu)`, for any
  exponent $`p` ({forward}`TauCeti.adjointKernel_eq_star_swapKernel`,
  {forward}`TauCeti.coeFn_adjointKernel`, {forward}`TauCeti.star_adjointKernel`), and
  $`T_K^\dagger = T_{K^\star}` for kernels in $`L^2`. The conjugate transpose is conjugate linear
  ({forward}`TauCeti.adjointKernel_add`, {forward}`TauCeti.adjointKernel_smul`), an involution
  ({forward}`TauCeti.adjointKernel_adjointKernel`), preserves norms
  ({forward}`TauCeti.norm_adjointKernel`) and, in $`L^2`, conjugates inner products
  ({forward}`TauCeti.inner_adjointKernel`).
* {forward}`TauCeti.aestronglyMeasurable_integral_mul_kernel`,
  {forward}`TauCeti.eLpNorm_integral_mul_kernel_le`, {forward}`TauCeti.memLp_integral_mul_kernel`:
  for s-finite measures, the composed kernel $`(x, z) \mapsto \int K_1(x, y) K_2(y, z) \, d\nu(y)`
  of two square-integrable functions is square integrable, with $`L^2` norm at most
  $`\|K_1\|_2 \|K_2\|_2` by the Cauchy–Schwarz inequality in $`y`.
* {forward}`TauCeti.compKernel`, {forward}`TauCeti.coeFn_compKernel`,
  {forward}`TauCeti.norm_compKernel_le`, {forward}`TauCeti.integralOperatorL2_compKernel`: the
  composed kernel $`K_1 \circ K_2` as an element of $`L^2(\mu \otimes \rho)`, and
  $`T_{K_1 \circ K_2} = T_{K_1} T_{K_2}`.

## References

* G. Teschl, _Mathematical Methods in Quantum Mechanics_, 2nd ed., AMS, 2014, §6.3, (6.8)–(6.9).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

/-! ### The flipped kernel -/

namespace MeasureTheory.Lp

variable [SFinite μ] [SFinite ν] {p : ℝ≥0∞}

/-- The flipped kernel $`(y, x) \mapsto K (x, y)` of a class $`K \in L^p(\mu \otimes \nu)`, an
element of $`L^p(\nu \otimes \mu)`. The conjugate transpose {forward}`TauCeti.adjointKernel` is its
pointwise conjugate. -/
def swapKernel (K : Lp 𝕜 p (μ.prod ν)) : Lp 𝕜 p (ν.prod μ) :=
  Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap K

/-- The flipped kernel is the composition with the swap {name}`Prod.swap`. -/
theorem swapKernel_eq_compMeasurePreserving (K : Lp 𝕜 p (μ.prod ν)) :
    swapKernel K = Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap K :=
  (rfl)

/-- The flipped kernel computes $`q \mapsto K(\operatorname{swap}(q))` almost everywhere. -/
theorem coeFn_swapKernel (K : Lp 𝕜 p (μ.prod ν)) :
    swapKernel K =ᵐ[ν.prod μ] fun q ↦ K q.swap :=
  coeFn_compMeasurePreserving K Measure.measurePreserving_swap

/-- Flipping a kernel preserves the $`L^p` norm. -/
@[simp]
theorem norm_swapKernel (K : Lp 𝕜 p (μ.prod ν)) : ‖swapKernel K‖ = ‖K‖ :=
  norm_compMeasurePreserving K Measure.measurePreserving_swap

/-- Flipping a kernel twice gives it back. -/
@[simp]
theorem swapKernel_swapKernel (K : Lp 𝕜 p (μ.prod ν)) : swapKernel (swapKernel K) = K := by
  simp only [swapKernel, ← compMeasurePreserving_comp_apply, Prod.swap_swap_eq,
    compMeasurePreserving_id_apply]

/-- Flipping a kernel commutes with pointwise conjugation. -/
@[simp]
theorem swapKernel_star (K : Lp 𝕜 p (μ.prod ν)) : swapKernel (star K) = star (swapKernel K) := by
  simpa only [swapKernel, starL_compLp] using
    ((starL 𝕜 : 𝕜 ≃L⋆[𝕜] 𝕜).toContinuousLinearMap.compLp_compMeasurePreserving
      Measure.measurePreserving_swap K).symm

/-- The flipped kernel bundled as a linear map, {name}`MeasureTheory.Lp.compMeasurePreservingₗ` for
the swap. Its algebra lemmas below are instances of {name}`map_zero`, {name}`map_add`,
{name}`map_neg`, {name}`map_sub` and {name}`map_smul`. -/
private def swapKernelₗ : Lp 𝕜 p (μ.prod ν) →ₗ[𝕜] Lp 𝕜 p (ν.prod μ) :=
  Lp.compMeasurePreservingₗ 𝕜 Prod.swap Measure.measurePreserving_swap

private theorem swapKernelₗ_apply (K : Lp 𝕜 p (μ.prod ν)) : swapKernelₗ K = swapKernel K :=
  rfl

/-- The flipped kernel of zero is zero. -/
@[simp]
theorem swapKernel_zero : swapKernel (0 : Lp 𝕜 p (μ.prod ν)) = 0 := by
  rw [← swapKernelₗ_apply, map_zero]

/-- Flipping a kernel is additive. -/
@[simp]
theorem swapKernel_add (K L : Lp 𝕜 p (μ.prod ν)) :
    swapKernel (K + L) = swapKernel K + swapKernel L := by
  simp only [← swapKernelₗ_apply, map_add]

/-- Flipping a kernel commutes with negation. -/
@[simp]
theorem swapKernel_neg (K : Lp 𝕜 p (μ.prod ν)) : swapKernel (-K) = -swapKernel K := by
  simp only [← swapKernelₗ_apply, map_neg]

/-- Flipping a kernel commutes with subtraction. -/
@[simp]
theorem swapKernel_sub (K L : Lp 𝕜 p (μ.prod ν)) :
    swapKernel (K - L) = swapKernel K - swapKernel L := by
  simp only [← swapKernelₗ_apply, map_sub]

/-- Flipping a kernel is linear: {lean}`swapKernel (c • K) = c • swapKernel K`. -/
@[simp]
theorem swapKernel_smul (c : 𝕜) (K : Lp 𝕜 p (μ.prod ν)) :
    swapKernel (c • K) = c • swapKernel K := by
  simp only [← swapKernelₗ_apply, map_smul]

end MeasureTheory.Lp

namespace TauCeti

variable [SFinite ν]

/-! ### Square-integrable kernels on functions -/

/-- *Cauchy–Schwarz for kernels.* The integral $`x \mapsto \int K(x, y) f(y) \, d\nu(y)` has $`L^2`
norm at most $`\|K\|_2 \|f\|_2`. -/
theorem eLpNorm_integral_mul_le {K : α × β → 𝕜} {f : β → 𝕜}
    (hK : AEStronglyMeasurable K (μ.prod ν)) (hf : AEStronglyMeasurable f ν) :
    eLpNorm (fun x ↦ ∫ y, K (x, y) * f y ∂ν) 2 μ ≤ eLpNorm K 2 (μ.prod ν) * eLpNorm f 2 ν := by
  calc eLpNorm (fun x ↦ ∫ y, K (x, y) * f y ∂ν) 2 μ
      ≤ eLpNorm (fun x ↦ eLpNorm f 2 ν * eLpNorm (fun y ↦ K (x, y)) 2 ν) 2 μ := by
        refine eLpNorm_mono_eNorm (hK.mul hf.comp_snd).integral_prod_right' fun x ↦ ?_
        rw [eNorm_eq_self, mul_comm]
        exact enorm_integral_mul_le (p := 2) (q := 2)
    _ = eLpNorm f 2 ν * eLpNorm K 2 (μ.prod ν) := by
        rw [eLpNorm_const_mul_ennreal hK.eLpNorm_prod_right,
          ← eLpNorm_prod_eq_eLpNorm_eLpNorm hK]
    _ = _ := mul_comm _ _

/-- For square-integrable {lean}`K` and {lean}`f`, the integral
$`x \mapsto \int K(x, y) f(y) \, d\nu(y)` is square integrable. -/
theorem memLp_integral_mul {K : α × β → 𝕜} {f : β → 𝕜} (hK : MemLp K 2 (μ.prod ν))
    (hf : MemLp f 2 ν) : MemLp (fun x ↦ ∫ y, K (x, y) * f y ∂ν) 2 μ :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
  (eLpNorm_integral_mul_le hK.aestronglyMeasurable hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top hK.eLpNorm_lt_top hf.eLpNorm_lt_top)

/-- For square-integrable {lean}`K` and {lean}`f`, the integrand $`y \mapsto K(x, y) f(y)` is
integrable for almost every $`x`. -/
theorem ae_integrable_kernel_mul {K : α × β → 𝕜} {f : β → 𝕜} (hK : MemLp K 2 (μ.prod ν))
    (hf : MemLp f 2 ν) : ∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * f y) ν := by
  filter_upwards [hK.ae_memLp_prod_right] with x hx
  exact hx.integrable_mul hf

/-! ### The integral operator -/

/-- The integral operator of a fixed kernel $`K \in L^2(\mu \otimes \nu)`; see
{forward}`integralOperatorL2`. -/
private def kernelOperator (K : Lp 𝕜 2 (μ.prod ν)) : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ :=
  integralOperatorLpOfBound (fun x y ↦ ContinuousLinearMap.mul 𝕜 𝕜 (K (x, y))) 2 2
    (fun f ↦ by
      simpa only [ContinuousLinearMap.mul_apply'] using
        ae_integrable_kernel_mul (Lp.memLp K) (Lp.memLp f))
    (fun f ↦ by
      simpa only [ContinuousLinearMap.mul_apply'] using
        memLp_integral_mul (Lp.memLp K) (Lp.memLp f))
    ‖K‖₊ fun f ↦ by
      simpa only [ContinuousLinearMap.mul_apply', ← Lp.eNorm_def, eNorm_eq_nnNorm] using
        eLpNorm_integral_mul_le (Lp.aestronglyMeasurable K) (Lp.aestronglyMeasurable f)

private theorem coeFn_kernelOperator (K : Lp 𝕜 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    kernelOperator K f =ᵐ[μ] fun x ↦ ∫ y, K (x, y) * f y ∂ν := by
  -- `kernelOperator K` is by definition `integralOperatorLpOfBound` of the kernel
  -- `ContinuousLinearMap.mul 𝕜 𝕜 (K (x, y))`, which `mul_apply'` turns into multiplication.
  refine (coeFn_integralOperatorLpOfBound f).trans (.of_forall fun x ↦ ?_)
  simp only [ContinuousLinearMap.mul_apply']

private theorem kernelOperator_eq_iff {K : Lp 𝕜 2 (μ.prod ν)} {f : Lp 𝕜 2 ν} {g : Lp 𝕜 2 μ} :
    kernelOperator K f = g ↔ (fun x ↦ ∫ y, K (x, y) * f y ∂ν) =ᵐ[μ] g := by
  simp only [kernelOperator, integralOperatorLpOfBound_eq_iff, ContinuousLinearMap.mul_apply']

private theorem norm_kernelOperator_le (K : Lp 𝕜 2 (μ.prod ν)) : ‖kernelOperator K‖ ≤ ‖K‖ :=
  norm_integralOperatorLpOfBound_le

private theorem kernelOperator_add (K L : Lp 𝕜 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    kernelOperator (K + L) f = kernelOperator K f + kernelOperator L f := by
  refine kernelOperator_eq_iff.mpr (EventuallyEq.symm ?_)
  filter_upwards [Lp.coeFn_add (kernelOperator K f) (kernelOperator L f),
    coeFn_kernelOperator K f, coeFn_kernelOperator L f,
    ae_integrable_kernel_mul (Lp.memLp K) (Lp.memLp f),
    ae_integrable_kernel_mul (Lp.memLp L) (Lp.memLp f),
    Measure.ae_ae_of_ae_prod (Lp.coeFn_add K L)] with x hx hK hL hiK hiL hKL
  rw [hx, Pi.add_apply, hK, hL, ← integral_add hiK hiL]
  refine integral_congr_ae ?_
  filter_upwards [hKL] with y hy
  rw [hy, Pi.add_apply, add_mul]

private theorem kernelOperator_smul (c : 𝕜) (K : Lp 𝕜 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    kernelOperator (c • K) f = c • kernelOperator K f := by
  refine kernelOperator_eq_iff.mpr (EventuallyEq.symm ?_)
  filter_upwards [Lp.coeFn_smul c (kernelOperator K f), coeFn_kernelOperator K f,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c K)] with x hx hK hcK
  rw [hx, Pi.smul_apply, hK, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hcK] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]

variable (μ ν) in
/-- *The integral operator of a square-integrable kernel.* A kernel $`K \in L^2(\mu \otimes \nu)`
acts by $`f \mapsto \left(x \mapsto \int K(x, y) f(y) \, d\nu(y)\right)` from $`L^2(\nu)` to
$`L^2(\mu)`; see {forward}`coeFn_integralOperatorL2`. The assignment is bilinear, and
$`\|\operatorname{integralOperatorL2}(\mu, \nu, K, f)\| \le \|K\| \|f\|`. -/
def integralOperatorL2 : Lp 𝕜 2 (μ.prod ν) →L[𝕜] Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ :=
  LinearMap.mkContinuous
    { toFun := kernelOperator
      map_add' K L := ContinuousLinearMap.ext (kernelOperator_add K L)
      map_smul' c K := ContinuousLinearMap.ext (kernelOperator_smul c K) }
    1 fun K ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      norm_kernelOperator_le K

/-- *The integral formula.* {lean}`integralOperatorL2 μ ν K f` is almost everywhere
$`x \mapsto \int K(x, y) f(y) \, d\nu(y)`; the integrand is integrable for almost every $`x` by
{name}`ae_integrable_kernel_mul`. -/
theorem coeFn_integralOperatorL2 (K : Lp 𝕜 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    integralOperatorL2 μ ν K f =ᵐ[μ] fun x ↦ ∫ y, K (x, y) * f y ∂ν :=
  coeFn_kernelOperator K f

/-- The integral operator applied to {lean}`f` is the unique $`L^2` class that agrees almost
everywhere with $`x \mapsto \int K(x, y) f(y) \, d\nu(y)`. -/
theorem integralOperatorL2_eq_iff {K : Lp 𝕜 2 (μ.prod ν)} {f : Lp 𝕜 2 ν} {g : Lp 𝕜 2 μ} :
    integralOperatorL2 μ ν K f = g ↔ (fun x ↦ ∫ y, K (x, y) * f y ∂ν) =ᵐ[μ] g :=
  kernelOperator_eq_iff

/-- The operator norm of the integral operator is at most the $`L^2` norm of its kernel. -/
theorem norm_integralOperatorL2_apply_le (K : Lp 𝕜 2 (μ.prod ν)) :
    ‖integralOperatorL2 μ ν K‖ ≤ ‖K‖ :=
  norm_kernelOperator_le K

/-- *The kernel pairing.* For $`h \in L^2(\mu)` and $`f \in L^2(\nu)`,
$`\langle h, T_K f \rangle = \langle h \otimes \operatorname{star}(f), K \rangle = \iint \overline{h(x)} K(x, y) f(y)`.
-/
theorem inner_integralOperatorL2 [SFinite μ] (K : Lp 𝕜 2 (μ.prod ν)) (h : Lp 𝕜 2 μ)
    (f : Lp 𝕜 2 ν) :
    ⟪h, integralOperatorL2 μ ν K f⟫_𝕜 = ⟪prodMul h (star f), K⟫_𝕜 := by
  have hint : Integrable (fun p : α × β ↦ conj (h p.1) * (K p * f p.2)) (μ.prod ν) := by
    have := ((Lp.memLp (star h)).mul_prod (Lp.memLp f)).integrable_mul (Lp.memLp K)
    refine this.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (coeFn_star h)] with p hp
    simp only [Function.comp_apply, Pi.star_apply, RCLike.star_def] at hp
    simp only [Pi.mul_apply, hp]
    ring
  rw [L2.inner_def, L2.inner_def]
  calc ∫ x, ⟪h x, integralOperatorL2 μ ν K f x⟫_𝕜 ∂μ
      = ∫ x, ∫ y, conj (h x) * (K (x, y) * f y) ∂ν ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_integralOperatorL2 K f] with x hx
        rw [hx, RCLike.inner_apply, integral_const_mul, mul_comm]
    _ = ∫ p, conj (h p.1) * (K p * f p.2) ∂(μ.prod ν) := (integral_prod _ hint).symm
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_prodMul h (star f),
          Measure.quasiMeasurePreserving_snd.ae_eq_comp (coeFn_star f)] with p hp hs
        simp only [Function.comp_apply, Pi.star_apply, RCLike.star_def] at hs
        simp only [hp, hs, RCLike.inner_apply, map_mul, RCLike.conj_conj]
        ring

/-- *Coefficients between indicators.* For $`K \in L^2(\mu \otimes \nu)` and measurable sets
{lean}`s`, {lean}`t` of finite measure, $`\langle 1_s, T_K 1_t \rangle = \int_{s \times t} K`. -/
theorem inner_indicatorConstLp_integralOperatorL2 [SFinite μ] (K : Lp 𝕜 2 (μ.prod ν))
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t)
    (hνt : ν t ≠ ∞) :
    ⟪indicatorConstLp 2 hs hμs (1 : 𝕜),
        integralOperatorL2 μ ν K (indicatorConstLp 2 ht hνt (1 : 𝕜))⟫_𝕜 =
      ∫ z in s ×ˢ t, K z ∂μ.prod ν := by
  rw [inner_integralOperatorL2, star_indicatorConstLp, star_one, prodMul_indicatorConstLp,
    mul_one, L2.inner_indicatorConstLp_one]

/-- *Matrix coefficients for counting measures.* For a kernel {lean}`K` in $`L^2` of the product of
counting measures, $`\langle \delta_i, T_K \delta_j \rangle = K(i, j)`, where $`\delta_i` is the
point mass of {name}`MeasureTheory.L2.countHilbertBasis`. -/
theorem inner_countHilbertBasis_integralOperatorL2 {ι κ : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Countable κ]
    (K : Lp 𝕜 2 ((Measure.count : Measure ι).prod (Measure.count : Measure κ))) (i : ι) (j : κ) :
    ⟪L2.countHilbertBasis 𝕜 ι i,
        integralOperatorL2 Measure.count Measure.count K (L2.countHilbertBasis 𝕜 κ j)⟫_𝕜 =
      K (i, j) := by
  rw [L2.countHilbertBasis_apply, L2.countHilbertBasis_apply,
    inner_indicatorConstLp_integralOperatorL2, Set.singleton_prod_singleton, integral_singleton,
    Measure.count_prod_count_real_singleton, one_smul]

/-- *Rank-one kernels.* The kernel {lean}`fun (x, y) ↦ w x * conj (u y)` gives the rank-one operator
{lean}`InnerProductSpace.rankOne 𝕜 w u`, which is $`\langle u, \cdot \rangle \cdot w`. -/
@[simp]
theorem integralOperatorL2_prodMul_star (w : Lp 𝕜 2 μ) (u : Lp 𝕜 2 ν) :
    integralOperatorL2 μ ν (prodMul w (star u)) = InnerProductSpace.rankOne 𝕜 w u := by
  ext1 f
  refine integralOperatorL2_eq_iff.2 ?_
  rw [InnerProductSpace.rankOne_apply]
  filter_upwards [Lp.coeFn_smul ⟪u, f⟫_𝕜 w,
    Measure.ae_ae_of_ae_prod (coeFn_prodMul w (star u))] with x hx hK
  rw [hx, Pi.smul_apply, smul_eq_mul, L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hK, coeFn_star u] with y hy hs
  simp only [hy, hs, Pi.star_apply, RCLike.star_def, RCLike.inner_apply]
  ring

/-- *Conjugating an integral operator by pointwise conjugation* conjugates its kernel:
$`\operatorname{star}(T_K(\operatorname{star}(f))) = T_{\operatorname{star}(K)}(f)`. -/
theorem star_integralOperatorL2_star (K : Lp 𝕜 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    star (integralOperatorL2 μ ν K (star f)) = integralOperatorL2 μ ν (star K) f := by
  refine (integralOperatorL2_eq_iff.2 ?_).symm
  have hK := Measure.ae_ae_of_ae_prod (coeFn_star K)
  filter_upwards [coeFn_star (integralOperatorL2 μ ν K (star f)),
    coeFn_integralOperatorL2 K (star f), hK] with x h₁ h₂ h₃
  rw [h₁, Pi.star_apply, h₂, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [h₃, coeFn_star f] with y hy hf
  rw [hy, hf, Pi.star_apply, Pi.star_apply, map_mul, RCLike.star_def, RCLike.conj_conj]

/-! ### The conjugate transpose kernel -/

section Adjoint

variable [SFinite μ]

section Exponent

variable {p : ℝ≥0∞}

/-- The conjugate transpose $`K^\star(x, y) = \overline{K(y, x)}` of a class
$`K \in L^p(\nu \otimes \mu)`, an element of $`L^p(\mu \otimes \nu)`: the pointwise conjugate of the
flipped kernel {lean}`MeasureTheory.Lp.swapKernel K`. For $`p = 2` it is the kernel of the adjoint
integral operator ({forward}`TauCeti.adjoint_integralOperatorL2`); for $`p = \infty` it transposes
Schur multiplier symbols. -/
def adjointKernel (K : Lp 𝕜 p (ν.prod μ)) : Lp 𝕜 p (μ.prod ν) :=
  star (swapKernel K)

/-- Conjugating the conjugate transpose gives the flipped kernel. -/
@[simp]
theorem star_adjointKernel (K : Lp 𝕜 p (ν.prod μ)) : star (adjointKernel K) = swapKernel K := by
  rw [adjointKernel, star_star]

/-- The conjugate transpose is {name}`star` after the flipped kernel
{name}`MeasureTheory.Lp.swapKernel`. -/
theorem adjointKernel_eq_star_swapKernel (K : Lp 𝕜 p (ν.prod μ)) :
    adjointKernel K = star (swapKernel K) :=
  (rfl)

/-- The conjugate transpose computes $`K^\star(q) = \overline{K(\operatorname{swap}(q))}` almost
everywhere. -/
theorem coeFn_adjointKernel (K : Lp 𝕜 p (ν.prod μ)) :
    adjointKernel K =ᵐ[μ.prod ν] fun q ↦ conj (K q.swap) := by
  filter_upwards [coeFn_star (swapKernel K), coeFn_swapKernel K] with q hs hc
  rw [adjointKernel, hs, Pi.star_apply, hc, RCLike.star_def]

/-- The conjugate transpose preserves the $`L^p` norm: $`\|K^\star\| = \|K\|`. -/
@[simp]
theorem norm_adjointKernel (K : Lp 𝕜 p (ν.prod μ)) : ‖adjointKernel K‖ = ‖K‖ := by
  rw [adjointKernel, Lp.norm_def, eLpNorm_congr_ae (coeFn_star _), eLpNorm_star, ← Lp.norm_def,
    norm_swapKernel]

/-- The conjugate transpose is an involution: $`K^{\star\star} = K`. -/
@[simp]
theorem adjointKernel_adjointKernel (K : Lp 𝕜 p (ν.prod μ)) :
    adjointKernel (adjointKernel K) = K := by
  rw [adjointKernel, adjointKernel, swapKernel_star, star_star, swapKernel_swapKernel]

/-- The conjugate transpose of zero is zero. -/
@[simp]
theorem adjointKernel_zero : adjointKernel (0 : Lp 𝕜 p (ν.prod μ)) = 0 := by
  rw [adjointKernel, swapKernel_zero, star_zero]

/-- The conjugate transpose is additive. -/
@[simp]
theorem adjointKernel_add (K L : Lp 𝕜 p (ν.prod μ)) :
    adjointKernel (K + L) = adjointKernel K + adjointKernel L := by
  simp only [adjointKernel, swapKernel_add, star_add]

/-- The conjugate transpose commutes with negation. -/
@[simp]
theorem adjointKernel_neg (K : Lp 𝕜 p (ν.prod μ)) :
    adjointKernel (-K) = -adjointKernel K := by
  simp only [adjointKernel, swapKernel_neg, star_neg]

/-- The conjugate transpose commutes with subtraction. -/
@[simp]
theorem adjointKernel_sub (K L : Lp 𝕜 p (ν.prod μ)) :
    adjointKernel (K - L) = adjointKernel K - adjointKernel L := by
  simp only [adjointKernel, swapKernel_sub, star_sub]

/-- The conjugate transpose is conjugate linear: $`(c \cdot K)^\star = \overline{c} \cdot K^\star`.
-/
@[simp]
theorem adjointKernel_smul (c : 𝕜) (K : Lp 𝕜 p (ν.prod μ)) :
    adjointKernel (c • K) = conj c • adjointKernel K := by
  simp only [adjointKernel, swapKernel_smul, star_smul, RCLike.star_def]

end Exponent

/-- The conjugate transpose preserves the $`L^2` pairing up to conjugation:
$`\langle K^\star, L^\star \rangle = \overline{\langle K, L \rangle} = \langle L, K \rangle`. -/
@[simp]
theorem inner_adjointKernel (K L : Lp 𝕜 2 (ν.prod μ)) :
    ⟪adjointKernel K, adjointKernel L⟫_𝕜 = ⟪L, K⟫_𝕜 := by
  rw [L2.inner_def, L2.inner_def, ← integral_prod_swap (μ := ν) (ν := μ)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_adjointKernel K, coeFn_adjointKernel L] with p hK hL
  rw [hK, hL, RCLike.inner_apply, RCLike.inner_apply, RCLike.conj_conj, mul_comm]

/-- *The kernel of the adjoint.* The adjoint of the integral operator of
$`K \in L^2(\nu \otimes \mu)` is the integral operator of the conjugate transpose kernel
{lean}`fun (x, y) ↦ conj (K (y, x))`. -/
@[simp]
theorem adjoint_integralOperatorL2 (K : Lp 𝕜 2 (ν.prod μ)) :
    ContinuousLinearMap.adjoint (integralOperatorL2 ν μ K) =
      integralOperatorL2 μ ν (adjointKernel K) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [← inner_conj_symm, inner_integralOperatorL2, inner_integralOperatorL2, L2.inner_def,
    L2.inner_def, ← integral_conj, ← integral_prod_swap (μ := ν) (ν := μ)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_prodMul g (star f), coeFn_adjointKernel K,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp (coeFn_prodMul f (star g)),
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (coeFn_star g),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (coeFn_star f)] with p h₁ h₂ h₃ hg hf
  simp only [Function.comp_apply, Pi.star_apply, RCLike.star_def, Prod.fst_swap,
    Prod.snd_swap] at h₃ hg hf
  simp only [h₁, h₂, h₃, hg, hf, RCLike.inner_apply, map_mul, RCLike.conj_conj]
  ring

end Adjoint

/-! ### Composition of kernels -/

section Composition

variable {γ : Type*} {mγ : MeasurableSpace γ} {ρ : Measure γ} [SFinite μ] [SFinite ρ]

section Function

variable {K₁ : α × β → 𝕜} {K₂ : β × γ → 𝕜}

/-- The composed kernel $`(x, z) \mapsto \int K_1(x, y) K_2(y, z) \, d\nu(y)` of two a.e. strongly
measurable functions is a.e. strongly measurable. -/
theorem aestronglyMeasurable_integral_mul_kernel (h₁ : AEStronglyMeasurable K₁ (μ.prod ν))
    (h₂ : AEStronglyMeasurable K₂ (ν.prod ρ)) :
    AEStronglyMeasurable (fun p : α × γ ↦ ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂ν) (μ.prod ρ) := by
  -- The integrand is measurable on `μ × (ν × ρ)`, which is `(μ × ρ) × ν` after reordering.
  have hA : AEStronglyMeasurable (fun q : α × β × γ ↦ K₁ (q.1, q.2.1)) (μ.prod (ν.prod ρ)) :=
    (h₁.comp_fst (ν := ρ)).comp_measurePreserving
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν ρ))
  have hB : AEStronglyMeasurable (fun q : α × β × γ ↦ K₂ q.2) (μ.prod (ν.prod ρ)) :=
    h₂.comp_snd
  have hH : AEStronglyMeasurable (fun q : (α × γ) × β ↦ K₁ (q.1.1, q.2) * K₂ (q.2, q.1.2))
      ((μ.prod ρ).prod ν) :=
    (hA.mul hB).comp_measurePreserving
      (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc μ ρ ν))
  exact hH.integral_prod_right'

/-- *Cauchy–Schwarz for composed kernels.* The composed kernel
$`(x, z) \mapsto \int K_1(x, y) K_2(y, z) \, d\nu(y)` has $`L^2` norm at most
$`\|K_1\|_2 \|K_2\|_2`. -/
theorem eLpNorm_integral_mul_kernel_le (h₁ : AEStronglyMeasurable K₁ (μ.prod ν))
    (h₂ : AEStronglyMeasurable K₂ (ν.prod ρ)) :
    eLpNorm (fun p : α × γ ↦ ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂ν) 2 (μ.prod ρ) ≤
      eLpNorm K₁ 2 (μ.prod ν) * eLpNorm K₂ 2 (ν.prod ρ) := by
  set F : α × γ → 𝕜 := fun p ↦ ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂ν
  have hF : AEStronglyMeasurable F (μ.prod ρ) := aestronglyMeasurable_integral_mul_kernel h₁ h₂
  calc eLpNorm F 2 (μ.prod ρ)
      = eLpNorm (fun z ↦ eLpNorm (fun x ↦ F (x, z)) 2 μ) 2 ρ :=
        eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF
    _ ≤ eLpNorm (fun z ↦ eLpNorm K₁ 2 (μ.prod ν) * eLpNorm (fun y ↦ K₂ (y, z)) 2 ν) 2 ρ := by
        refine eLpNorm_mono_eNorm_ae hF.eLpNorm_prod_left ?_
        filter_upwards [h₂.prod_swap.prodMk_left] with z hz
        simp only [eNorm_eq_self]
        exact eLpNorm_integral_mul_le (f := fun y ↦ K₂ (y, z)) h₁ hz
    _ = eLpNorm K₁ 2 (μ.prod ν) * eLpNorm K₂ 2 (ν.prod ρ) := by
        rw [eLpNorm_const_mul_ennreal h₂.eLpNorm_prod_left,
          eLpNorm_prod_eq_eLpNorm_eLpNorm_left h₂]

/-- The composed kernel of two square-integrable functions is square integrable. -/
theorem memLp_integral_mul_kernel (h₁ : MemLp K₁ 2 (μ.prod ν)) (h₂ : MemLp K₂ 2 (ν.prod ρ)) :
    MemLp (fun p : α × γ ↦ ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂ν) 2 (μ.prod ρ) :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
  (eLpNorm_integral_mul_kernel_le h₁.aestronglyMeasurable h₂.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top h₁.eLpNorm_lt_top h₂.eLpNorm_lt_top)

end Function

/-- The *composed kernel* $`(K_1 \circ K_2)(x, z) = \int K_1(x, y) K_2(y, z) \, d\nu(y)` of
$`K_1 \in L^2(\mu \otimes \nu)` and $`K_2 \in L^2(\nu \otimes \rho)`, an element of
$`L^2(\mu \otimes \rho)`. Its integral operator is the composition of those of {lean}`K₁` and
{lean}`K₂` ({forward}`TauCeti.integralOperatorL2_compKernel`). -/
def compKernel (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) : Lp 𝕜 2 (μ.prod ρ) :=
  (memLp_integral_mul_kernel (Lp.memLp K₁) (Lp.memLp K₂)).toLp _

/-- The composed kernel is almost everywhere $`(x, z) \mapsto \int K_1(x, y) K_2(y, z) \, d\nu(y)`.
-/
theorem coeFn_compKernel (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    compKernel K₁ K₂ =ᵐ[μ.prod ρ] fun p ↦ ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂ν :=
  MemLp.coeFn_toLp _

/-- $`\|K_1 \circ K_2\|_2 \le \|K_1\|_2 \|K_2\|_2`. -/
theorem norm_compKernel_le (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    ‖compKernel K₁ K₂‖ ≤ ‖K₁‖ * ‖K₂‖ := by
  rw [compKernel, Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top K₁) (Lp.eLpNorm_ne_top K₂))
    (eLpNorm_integral_mul_kernel_le (Lp.aestronglyMeasurable K₁) (Lp.aestronglyMeasurable K₂))

/-- *The kernel of a composition.* For $`K_1 \in L^2(\mu \otimes \nu)` and
$`K_2 \in L^2(\nu \otimes \rho)`, $`T_{K_1 \circ K_2} = T_{K_1} T_{K_2}`. -/
@[simp]
theorem integralOperatorL2_compKernel (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    integralOperatorL2 μ ρ (compKernel K₁ K₂) =
      integralOperatorL2 μ ν K₁ ∘L integralOperatorL2 ν ρ K₂ := by
  ext1 g
  rw [ContinuousLinearMap.comp_apply, integralOperatorL2_eq_iff]
  -- The function `y ↦ ∫ ‖K₂ (y, z)‖ ‖g z‖ dρ(z)` is square integrable.
  have hS : MemLp (fun y ↦ ∫ z, ‖K₂ (y, z)‖ * ‖g z‖ ∂ρ) 2 ν :=
    memLp_integral_mul (K := fun q : β × γ ↦ ‖K₂ q‖) (Lp.memLp K₂).norm (Lp.memLp g).norm
  filter_upwards [coeFn_integralOperatorL2 K₁ (integralOperatorL2 ν ρ K₂ g),
    Measure.ae_ae_of_ae_prod (coeFn_compKernel K₁ K₂),
    (Lp.memLp K₁).ae_memLp_prod_right] with x hx hc hK₁
  rw [hx]
  -- Fubini on `ν × ρ` for `(y, z) ↦ K₁ (x, y) K₂ (y, z) g z`.
  have hint : Integrable (Function.uncurry fun y z ↦ K₁ (x, y) * (K₂ (y, z) * g z))
      (ν.prod ρ) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun y z ↦ K₁ (x, y) * (K₂ (y, z) * g z))
        (ν.prod ρ) :=
      hK₁.aestronglyMeasurable.comp_fst.mul
        ((Lp.aestronglyMeasurable K₂).mul (Lp.aestronglyMeasurable g).comp_snd)
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_integrable_kernel_mul (Lp.memLp K₂) (Lp.memLp g)] with y hy
      exact hy.const_mul (K₁ (x, y))
    · have h := hK₁.norm.integrable_mul hS
      refine h.congr (.of_forall fun y ↦ ?_)
      simp only [Function.uncurry_apply_pair, norm_mul, Pi.mul_apply, ← integral_const_mul]
  calc ∫ z, compKernel K₁ K₂ (x, z) * g z ∂ρ
      = ∫ z, ∫ y, K₁ (x, y) * (K₂ (y, z) * g z) ∂ν ∂ρ := by
        refine integral_congr_ae ?_
        filter_upwards [hc] with z hz
        rw [hz, ← integral_mul_const]
        simp only [mul_assoc]
    _ = ∫ y, ∫ z, K₁ (x, y) * (K₂ (y, z) * g z) ∂ρ ∂ν := (integral_integral_swap hint).symm
    _ = ∫ y, K₁ (x, y) * integralOperatorL2 ν ρ K₂ g y ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_integralOperatorL2 K₂ g] with y hy
        rw [hy, integral_const_mul]

end Composition

end TauCeti
