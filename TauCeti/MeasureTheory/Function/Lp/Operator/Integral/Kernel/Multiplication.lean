/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernels of Hilbert–Schmidt operators multiplied by bounded functions

Let $`\mu` and $`\nu` be measures on $`\alpha` and $`\beta`, with $`\nu` s-finite, and scalars
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`. For essentially bounded $`f \in L^{\infty}(\mu)` and
$`g \in L^{\infty}(\nu)`, write $`D_f` for the multiplication operator
{name}`MeasureTheory.Lp.multiplicationOperator` applied to $`f` on $`L^2(\mu)`. For a kernel
$`K \in L^2(\mu \otimes \nu)`, the kernel

$`(f \otimes g \cdot K)(x, y) = f(x) \cdot K(x, y) \cdot g(y)`

is again square integrable, and its integral operator is $`D_f T_K D_g`. For σ-finite measures
this computes the kernel of $`D_f A D_g` for a Hilbert–Schmidt operator $`A`:
$`k_{D_f A D_g}(x, y) = f(x) \, k_A(x, y) \, g(y)` for almost every $`(x, y)`.

## Main declarations

* {forward}`MeasureTheory.Lp.coeFn_multiplicationOperator_prodMul`,
  {forward}`MeasureTheory.Lp.norm_multiplicationOperator_prodMul_apply_le`: the function
  $`(x, y) \mapsto f(x) \, K(x, y) \, g(y)` in $`L^p(\mu \otimes \nu)`, written as
  $`D_{f \otimes g} K` with $`f \otimes g` given by {name}`MeasureTheory.Lp.prodMul` applied to $`f`
  and $`g`.
* {forward}`MeasureTheory.Lp.swapKernel_multiplicationOperator`: flipping the kernel $`M \cdot K`
  gives $`M^t \cdot K^t`, where $`M^t (y, x) = M (x, y)`.
* {forward}`TauCeti.integralOperatorL2_multiplicationOperator_prodMul`:
  $`T_{f \otimes g \cdot K} = D_f T_K D_g`.
* {forward}`TauCeti.SchattenClass.kernel_eq_multiplicationOperator_prodMul`,
  {forward}`TauCeti.SchattenClass.kernel_ae_eq_mul_mul`: the kernel of $`D_f A D_g`.

## References

* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, revised
  edition, Academic Press, 1980, §VI.6.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp
open scoped ENNReal

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

namespace MeasureTheory.Lp

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Multiplying $`K \in L^p(\mu \otimes \nu)` by $`f \otimes g` gives almost everywhere
$`(x, y) \mapsto f(x) \, K(x, y) \, g(y)`. -/
theorem coeFn_multiplicationOperator_prodMul (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν)
    (K : Lp 𝕜 p (μ.prod ν)) :
    multiplicationOperator (prodMul f g) K =ᵐ[μ.prod ν] fun z ↦ f z.1 * K z * g z.2 := by
  filter_upwards [multiplicationOperator_ae (prodMul f g) K, coeFn_prodMul f g] with z hz hfg
  rw [hz, hfg, smul_eq_mul]
  ring

/-- $`\|f \otimes g \cdot K\|_p \le \|f\|_{\infty} \|g\|_{\infty} \|K\|_p`. -/
theorem norm_multiplicationOperator_prodMul_apply_le (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν)
    (K : Lp 𝕜 p (μ.prod ν)) :
    ‖multiplicationOperator (prodMul f g) K‖ ≤ ‖f‖ * ‖g‖ * ‖K‖ :=
  (norm_multiplicationOperator_apply_le _ K).trans
    (mul_le_mul_of_nonneg_right (norm_prodMul_le f g) (norm_nonneg K))

end NormedField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- *Flipping a product kernel*: the flip of $`M \cdot K` is $`M^t \cdot K^t`, where
$`M^t (y, x) = M (x, y)`. -/
@[simp]
theorem swapKernel_multiplicationOperator [SFinite μ] [SFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (M : Lp 𝕜 ∞ (μ.prod ν)) (K : Lp 𝕜 p (μ.prod ν)) :
    swapKernel (multiplicationOperator M K) =
      multiplicationOperator (swapKernel M) (swapKernel K) := by
  rw [swapKernel_eq_compMeasurePreserving, swapKernel_eq_compMeasurePreserving,
    swapKernel_eq_compMeasurePreserving, compMeasurePreserving_multiplicationOperator_apply]

end RCLike

end MeasureTheory.Lp

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-- *Multiplication kernels.* For $`f \in L^{\infty}(\mu)`, $`g \in L^{\infty}(\nu)` and
$`K \in L^2(\mu \otimes \nu)`, the integral operator of $`(x, y) \mapsto f(x) \, K(x, y) \, g(y)` is
$`D_f T_K D_g`. -/
@[simp]
theorem integralOperatorL2_multiplicationOperator_prodMul [SFinite ν] (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν)
    (K : Lp 𝕜 2 (μ.prod ν)) :
    integralOperatorL2 μ ν (multiplicationOperator (prodMul f g) K) =
      multiplicationOperator f ∘L integralOperatorL2 μ ν K ∘L multiplicationOperator g := by
  ext1 u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, integralOperatorL2_eq_iff]
  filter_upwards [multiplicationOperator_ae f (integralOperatorL2 μ ν K
      (multiplicationOperator g u)),
    coeFn_integralOperatorL2 K (multiplicationOperator g u),
    Measure.ae_ae_of_ae_prod (coeFn_multiplicationOperator_prodMul f g K)] with x hx hK hm
  rw [hx, hK, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hm, multiplicationOperator_ae g u] with y hy hg
  rw [hy, hg, smul_eq_mul]
  ring

namespace SchattenClass

variable [SigmaFinite μ] [SigmaFinite ν]

/-- *The kernel of $`D_f A D_g`.* If $`C = D_f A D_g` for a Hilbert–Schmidt operator
$`A \in S_2(L^2(\nu), L^2(\mu))`, then $`k_C = f \otimes g \cdot k_A`. -/
theorem kernel_eq_multiplicationOperator_prodMul (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν)
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) {C : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)}
    (h : C.toContinuousLinearMap =
      multiplicationOperator f ∘L A.toContinuousLinearMap ∘L multiplicationOperator g) :
    kernel C = multiplicationOperator (prodMul f g) (kernel A) := by
  rw [kernel_eq_iff, integralOperatorL2_multiplicationOperator_prodMul, integralOperatorL2_kernel,
    h]

/-- *The kernel of $`D_f A D_g`*, pointwise: if $`C = D_f A D_g`, then
$`k_C(x, y) = f(x) \cdot k_A(x, y) \cdot g(y)` for almost every $`(x, y)`. -/
theorem kernel_ae_eq_mul_mul (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν)
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) {C : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)}
    (h : C.toContinuousLinearMap =
      multiplicationOperator f ∘L A.toContinuousLinearMap ∘L multiplicationOperator g) :
    kernel C =ᵐ[μ.prod ν] fun p ↦ f p.1 * kernel A p * g p.2 := by
  rw [kernel_eq_multiplicationOperator_prodMul f g A h]
  exact coeFn_multiplicationOperator_prodMul _ _ _

end SchattenClass

end TauCeti
