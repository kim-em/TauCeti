/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.HilbertSchmidt
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace of a product of integral operators

Let $`\mu` and $`\nu` be σ-finite measures on $`\alpha` and $`\beta`, with scalars
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, and write $`T_K : L^2(\nu) \to L^2(\mu)`, that is
{name}`TauCeti.integralOperatorL2` applied to $`\mu`, $`\nu` and $`K`, for the Hilbert–Schmidt
operator of a kernel $`K \in L^2(\mu \otimes \nu)`. For kernels $`K_1 \in L^2(\mu \otimes \nu)` and
$`K_2 \in L^2(\nu \otimes \mu)` the composite $`T_{K_1} T_{K_2}` is trace class, as a product of two
Hilbert–Schmidt operators, and

$`\operatorname{Tr}(T_{K_1} T_{K_2}) = \int\int K_1(x, y) K_2(y, x) \, d\nu(y) \, d\mu(x)`.

The proof combines two identities about integral operators proved in earlier files.

* The adjoint of $`T_K` is the integral operator of the conjugate transpose kernel
  $`K^{\star}(x, y) = \operatorname{conj}(K(y, x))` ({name}`TauCeti.adjoint_integralOperatorL2`, in
  {module}`TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2`).
* The Hilbert–Schmidt pairing of two integral operators is the $`L^2` pairing of their kernels:
  $`\sum_j \langle T_K b_j, T_L b_j \rangle = \langle K, L \rangle` along any Hilbert basis $`(b_j)`
  of $`L^2(\nu)` ({name}`TauCeti.hasSum_inner_integralOperatorL2_apply`, in
  {module}`TauCeti.MeasureTheory.Function.Lp.Operator.Integral.HilbertSchmidt`). As a trace this is
  $`\operatorname{Tr}(T_K^{\dagger} T_L) = \langle K, L \rangle`.

Writing $`T_{K_1} = (T_{K_1^{\star}})^{\dagger}`, the trace $`\operatorname{Tr} (T_{K_1} T_{K_2})`
is the Hilbert–Schmidt pairing $`\langle K_1^{\star}, K_2 \rangle`, which is the displayed double
integral after the measure-preserving swap $`\mu \otimes \nu \simeq \nu \otimes \mu`. Fubini applies
because $`K_1 (x, y) K_2 (y, x)` is absolutely integrable
({name}`MeasureTheory.Lp.integrable_mul_comp_swap`, in
{module}`TauCeti.MeasureTheory.Function.Lp.Product`).

A class in $`L^2(\mu \otimes \mu)` has no well-defined values on the diagonal, which is a null set
in general. The diagonal form of the trace formula therefore takes a function $`K` on
$`\alpha \times \alpha`, supplied by the user, whose diagonal values are almost everywhere the
integrals $`\int K_1(x, y) K_2(y, x) \, d\mu(y)`, for instance a continuous kernel of the composite.
Then $`\operatorname{Tr}(T_{K_1} T_{K_2}) = \int K(x, x) \, d\mu(x)`
({forward}`TauCeti.trace_integralOperatorL2_comp_eq_integral_diag`).

## Main declarations

* {forward}`TauCeti.trace_adjoint_integralOperatorL2_comp`:
  $`\operatorname{Tr}(T_K^{\dagger} T_L) = \langle K, L \rangle`.
* {forward}`TauCeti.trace_integralOperatorL2_comp`:
  $`\operatorname{Tr}(T_{K_1} T_{K_2}) = \int K_1(x, y) K_2(y, x) \, d(\mu \otimes \nu)`.
* {forward}`TauCeti.trace_integralOperatorL2_comp_eq_integral_integral`: the same as an iterated
  integral.
* {forward}`TauCeti.trace_integralOperatorL2_comp_eq_integral_diag`: the diagonal trace formula
  $`\operatorname{Tr}(T_{K_1} T_{K_2}) = \int K(x, x) \, d\mu(x)`.

## References

* G. Teschl, _Mathematical Methods in Quantum Mechanics_, 2nd ed., AMS, 2014, §6.3,
  (6.10)–(6.12) and Lemma 6.15.
* The diagonal trace formula is the one used by the Riemann-Masullo formalization
  (https://github.com/mccorvie/riemann-masullo, the source's trace lemma for composites of integral
  kernel operators in the source's file for section 3b of Appendix C). No code is copied; here the
  proof is the Hilbert–Schmidt pairing of
  {module}`TauCeti.MeasureTheory.Function.Lp.Operator.Integral.HilbertSchmidt` and
  {module}`TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt`.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

namespace TauCeti

variable [SigmaFinite μ] [SigmaFinite ν]

/-- *The Hilbert–Schmidt pairing of integral operators as a trace.* For kernels
$`K, L \in L^2(\mu \otimes \nu)`, $`\operatorname{Tr}(T_K^{\dagger} T_L) = \langle K, L \rangle`. -/
theorem trace_adjoint_integralOperatorL2_comp (K L : Lp 𝕜 2 (μ.prod ν)) :
    (ContinuousLinearMap.adjoint (integralOperatorL2 μ ν K) ∘L integralOperatorL2 μ ν L).trace =
      ⟪K, L⟫_𝕜 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  exact (ContinuousLinearMap.hasSum_inner_apply_apply_trace_adjoint_comp
    (integralOperatorL2_mem_finiteSubmodule_hilbertSchmidt K)
    (integralOperatorL2_mem_finiteSubmodule_hilbertSchmidt L) b).unique
    (hasSum_inner_integralOperatorL2_apply K L b)

/-- *The trace of a product of integral operators.* For kernels $`K_1 \in L^2(\mu \otimes \nu)` and
$`K_2 \in L^2(\nu \otimes \mu)`, the trace-class operator $`T_{K_1} T_{K_2}` on $`L^2(\mu)` has
trace $`\int K_1(x, y) K_2(y, x) \, d(\mu \otimes \nu)`. -/
theorem trace_integralOperatorL2_comp (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod μ)) :
    (integralOperatorL2 μ ν K₁ ∘L integralOperatorL2 ν μ K₂).trace =
      ∫ p, K₁ p * K₂ p.swap ∂(μ.prod ν) := by
  have h : integralOperatorL2 μ ν K₁ =
      ContinuousLinearMap.adjoint (integralOperatorL2 ν μ (adjointKernel K₁)) := by
    rw [adjoint_integralOperatorL2, adjointKernel_adjointKernel]
  rw [h, trace_adjoint_integralOperatorL2_comp, L2.inner_def,
    ← integral_prod_swap (μ := μ) (ν := ν)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_adjointKernel K₁] with q hq
  rw [RCLike.inner_apply, hq, RCLike.conj_conj, Prod.swap_swap, mul_comm]

/-- *The trace of a product of integral operators as an iterated integral.* For kernels
$`K_1 \in L^2(\mu \otimes \nu)` and $`K_2 \in L^2(\nu \otimes \mu)`,
$`\operatorname{Tr}(T_{K_1} T_{K_2}) = \int \left(\int K_1(x, y) K_2(y, x) \, d\nu(y)\right) d\mu(x)`.
-/
theorem trace_integralOperatorL2_comp_eq_integral_integral (K₁ : Lp 𝕜 2 (μ.prod ν))
    (K₂ : Lp 𝕜 2 (ν.prod μ)) :
    (integralOperatorL2 μ ν K₁ ∘L integralOperatorL2 ν μ K₂).trace =
      ∫ x, ∫ y, K₁ (x, y) * K₂ (y, x) ∂ν ∂μ := by
  rw [trace_integralOperatorL2_comp, integral_prod _ (integrable_mul_comp_swap K₁ K₂)]
  simp only [Prod.swap_prod_mk]

/-- *The diagonal trace formula.* Let $`K_1, K_2 \in L^2(\mu \otimes \mu)`. If a function {lean}`K`
on $`\alpha \times \alpha` has diagonal values $`K(x, x) = \int K_1(x, y) K_2(y, x) \, d\mu(y)` for
almost every $`x`, then $`\operatorname{Tr}(T_{K_1} T_{K_2}) = \int K(x, x) \, d\mu(x)`.

The hypothesis fixes the values of {lean}`K` on the diagonal, which a class in
$`L^2(\mu \otimes \mu)` does not determine. It holds, for instance, when
$`K(x, z) = \int K_1(x, y) K_2(y, z) \, d\mu(y)` at every diagonal point outside a {lean}`μ`-null
set. Its right-hand side does not depend on the representatives of {lean}`K₁` and {lean}`K₂`, and it
is automatically almost everywhere strongly measurable in $`x`. -/
theorem trace_integralOperatorL2_comp_eq_integral_diag (K₁ K₂ : Lp 𝕜 2 (μ.prod μ))
    {K : α × α → 𝕜} (hK : ∀ᵐ x ∂μ, K (x, x) = ∫ y, K₁ (x, y) * K₂ (y, x) ∂μ) :
    (integralOperatorL2 μ μ K₁ ∘L integralOperatorL2 μ μ K₂).trace = ∫ x, K (x, x) ∂μ := by
  rw [trace_integralOperatorL2_comp_eq_integral_integral]
  exact integral_congr_ae (hK.mono fun _ hx ↦ hx.symm)

end TauCeti
