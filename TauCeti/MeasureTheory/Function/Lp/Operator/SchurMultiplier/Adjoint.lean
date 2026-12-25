/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The operator adjoint of a Schur multiplier

Let $`\mu` and $`\nu` be σ-finite measures, with scalars $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{C}`. For a symbol $`M \in L^{\infty}(\mu \otimes \nu)` let
$`M^{\star} \in L^{\infty}(\nu \otimes \mu)` be its conjugate transpose,
$`M^{\star}(y, x) = \operatorname{conj}(M(x, y))`, the exponent $`\infty` case of
{name}`TauCeti.adjointKernel`. It is multiplicative ({forward}`TauCeti.adjointKernel_mul`,
{forward}`TauCeti.adjointKernel_one`). Taking adjoints of operators turns the Schur multiplier with
symbol $`M` into the one with symbol $`M^{\star}`:

$`S_M(A)^{\dagger} = S_{M^{\star}}(A^{\dagger})`

for $`A \in S_2(L^2(\nu), L^2(\mu))` ({forward}`TauCeti.adjoint_schurMultiplierOperator`). The
adjoint $`A^{\dagger}` lies in $`S_2(L^2(\mu), L^2(\nu))`; the statement takes any $`B` there with
$`B = A^{\dagger}` as operators. In kernel form, the conjugate transpose of $`M \cdot k` is
$`M^{\star} \cdot k^{\star}` ({forward}`TauCeti.adjointKernel_multiplicationOperator`, for $`k` in
any $`L^p` with $`1 \le p`).

This is a different statement from the adjoint of $`S_M` for the Hilbert–Schmidt inner product,
which is $`S_{\operatorname{star}(M)}` ({name}`TauCeti.trace_adjoint_schurMultiplierOperator_comp`).

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. *160* (2011), 71–116, for Schur multipliers on $`S_2`.
* J. M. Conde-Alonso, A. M. González-Pérez, J. Parcet and E. Tablate, *Schur multipliers in
  Schatten–von Neumann classes*, Ann. of Math. (2) *198* (2023), 1229–1260, for Schur
  multipliers on $`S_2` and their algebra.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

section Symbol

variable [SFinite μ] [SFinite ν]

/-- The conjugate transpose of symbols is multiplicative: $`(M N)^{\star} = M^{\star} N^{\star}`. -/
@[simp]
theorem adjointKernel_mul (M N : Lp 𝕜 ∞ (ν.prod μ)) :
    adjointKernel (M * N) = adjointKernel M * adjointKernel N := by
  refine Lp.ext ?_
  filter_upwards [coeFn_adjointKernel (M * N), coeFn_mul (adjointKernel M) (adjointKernel N),
    coeFn_adjointKernel M, coeFn_adjointKernel N,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp (coeFn_mul M N)]
    with q h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply, Pi.mul_apply] at h₂ h₅
  rw [h₁, h₂, h₃, h₄, h₅, map_mul]

/-- The conjugate transpose of the constant symbol $`1` is $`1`. -/
@[simp]
theorem adjointKernel_one : adjointKernel (1 : Lp 𝕜 ∞ (ν.prod μ)) = 1 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_adjointKernel (1 : Lp 𝕜 ∞ (ν.prod μ)), coeFn_one (E := 𝕜),
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
      (coeFn_one (E := 𝕜) (μ := ν.prod μ))] with q h₁ h₂ h₃
  simp only [Function.comp_apply, Pi.one_apply] at h₂ h₃
  rw [h₁, h₂, h₃, map_one]

/-- *The kernel form of the adjoint*: the conjugate transpose of $`M \cdot K` is
$`M^{\star} \cdot K^{\star}`. -/
@[simp]
theorem adjointKernel_multiplicationOperator {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (M : Lp 𝕜 ∞ (μ.prod ν)) (K : Lp 𝕜 p (μ.prod ν)) :
    adjointKernel (multiplicationOperator M K) =
      multiplicationOperator (adjointKernel M) (adjointKernel K) := by
  rw [adjointKernel_eq_star_swapKernel, adjointKernel_eq_star_swapKernel,
    adjointKernel_eq_star_swapKernel, swapKernel_eq_compMeasurePreserving,
    swapKernel_eq_compMeasurePreserving, swapKernel_eq_compMeasurePreserving,
    compMeasurePreserving_multiplicationOperator_apply, star_multiplicationOperator]

end Symbol

variable [SigmaFinite μ] [SigmaFinite ν]

/-- *The adjoint of a Schur multiplier*: $`S_M(A)^{\dagger} = S_{M^{\star}}(A^{\dagger})`, where
$`M^{\star}(y, x) = \operatorname{conj}(M(x, y))`, for any $`B \in S_2(L^2(\mu), L^2(\nu))` with
$`B = A^{\dagger}` as operators.
-/
theorem adjoint_schurMultiplierOperator (M : Lp 𝕜 ∞ (μ.prod ν))
    {A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)} {B : SchattenClass 𝕜 2 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)}
    (h : B.toContinuousLinearMap = ContinuousLinearMap.adjoint A.toContinuousLinearMap) :
    ContinuousLinearMap.adjoint (schurMultiplierOperator M A).toContinuousLinearMap =
      (schurMultiplierOperator (adjointKernel M) B).toContinuousLinearMap := by
  rw [SchattenClass.toContinuousLinearMap_schurMultiplierOperator,
    SchattenClass.toContinuousLinearMap_schurMultiplierOperator, adjoint_integralOperatorL2,
    adjointKernel_multiplicationOperator, SchattenClass.kernel_eq_adjointKernel h]

/-- *The adjoint of a Schur multiplier in $`S_2`*: if $`B = S_M(A)^{\dagger}` and $`C = A^{\dagger}`
as operators, then $`B = S_{M^{\star}}(C)`. -/
theorem SchattenClass.eq_schurMultiplierOperator_of_adjoint (M : Lp 𝕜 ∞ (μ.prod ν))
    {A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)} {B C : SchattenClass 𝕜 2 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)}
    (hB : B.toContinuousLinearMap =
      ContinuousLinearMap.adjoint (schurMultiplierOperator M A).toContinuousLinearMap)
    (hC : C.toContinuousLinearMap = ContinuousLinearMap.adjoint A.toContinuousLinearMap) :
    B = schurMultiplierOperator (adjointKernel M) C :=
  OperatorGauge.Carrier.toContinuousLinearMap_injective
    (hB.trans (adjoint_schurMultiplierOperator M hC))

end TauCeti
