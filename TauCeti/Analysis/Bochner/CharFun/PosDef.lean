/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Basic
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# A measure's characteristic function is positive definite

This file proves the "easy" (necessary) direction of Bochner's theorem: the characteristic
function $`\operatorname{charFun}(\mu)` of a measure $`\mu` on a real inner product space $`E` is a
_positive-definite function_. Concretely, for every finite family $`(c_i, t_i)` the Hermitian
form

$`\sum_i \sum_j c_i \cdot \operatorname{conj}(c_j) \cdot \operatorname{charFun}(\mu)(t_i - t_j)`

is a nonnegative real number
({forward (full := TauCeti.charFun_sum_mul_conj_nonneg)}`charFun_sum_mul_conj_nonneg`), equivalently
the kernel $`(x, y) \mapsto \operatorname{charFun}(\mu)(x - y)` on $`E` is positive semidefinite
({forward (full := TauCeti.posSemidef_charFun)}`posSemidef_charFun`). Both hold for every measure
$`\mu`, since $`\operatorname{charFun}(\mu)` vanishes when $`\mu` is not finite. For a finite
measure $`\mu`, the Hermitian form is the integral
$`\int \left\| \sum_i c_i \cdot \exp(\langle y, t_i \rangle \cdot I) \right\|^2 \, d\mu(y)`
({forward (full := TauCeti.charFun_sum_mul_conj_eq_integral)}`charFun_sum_mul_conj_eq_integral`).

The results are stated directly on Mathlib's {name}`MeasureTheory.charFun`, so they need no
positive-definiteness _predicate_; this is the half of Bochner's theorem that is provable without
the harder measure-extraction (Riesz–Markov / Lévy–Prokhorov) machinery.

{name (full := MeasureTheory.charFun)}`charFun` and
{name (full := BoundedContinuousFunction.innerProbChar)}`innerProbChar` are from
{module}`Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic`; positive semidefiniteness of
complex matrices is Mathlib's {name}`Matrix.PosSemidef`.
-/

public section

open MeasureTheory BoundedContinuousFunction RealInnerProductSpace Complex ComplexConjugate

open scoped ComplexOrder

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem sq_norm_sum_mul_exp_inner {ι : Type*} (s : Finset ι) (c : ι → ℂ) (t : ι → E)
    (y : E) : ((‖∑ i ∈ s, c i * exp (⟪y, t i⟫ * I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * exp (⟪y, t i - t j⟫ * I) := by
  rw [ofReal_pow, ← mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← exp_mul_conj_exp_inner]
  ring

/-- For a finite measure {lean}`μ`, the Hermitian form of {lean}`charFun μ` over a finite family
$`(c_i, t_i)` equals the integral of the squared modulus
$`\left\| \sum_i c_i \cdot \exp(\langle y, t_i \rangle \cdot I) \right\|^2`, a manifestly
nonnegative function. -/
theorem charFun_sum_mul_conj_eq_integral {ι : Type*} (s : Finset ι) (c : ι → ℂ) (t : ι → E) :
    ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * charFun μ (t i - t j) =
      ((∫ y, ‖∑ i ∈ s, c i * exp (⟪y, t i⟫ * I)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hint (i j : ι) : Integrable (fun y => c i * conj (c j) * exp (⟪y, t i - t j⟫ * I)) μ :=
    (integrable_exp_inner_mul_I _).const_mul _
  simp_rw [← integral_complex_ofReal, sq_norm_sum_mul_exp_inner,
    integral_finsetSum s fun i _ => integrable_finsetSum s fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum s fun j _ => hint i j]
  simp_rw [integral_const_mul, charFun_apply]

omit [IsFiniteMeasure μ] in
/-- The Hermitian form of {lean}`charFun μ` over a finite family $`(c_i, t_i)` is a nonnegative
real: {lean}`charFun μ` is a positive-definite function. For a measure that is not finite,
{lean}`charFun μ` vanishes. -/
theorem charFun_sum_mul_conj_nonneg {ι : Type*} (s : Finset ι) (c : ι → ℂ) (t : ι → E) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * charFun μ (t i - t j) := by
  by_cases hμ : IsFiniteMeasure μ
  · rw [charFun_sum_mul_conj_eq_integral, zero_le_real]
    exact integral_nonneg fun _ => by positivity
  · simp [charFun_of_not_isFiniteMeasure hμ]

omit [IsFiniteMeasure μ] in
/-- The subtraction kernel {lean}`fun (x y : E) => charFun μ (x - y)` of a measure is positive
semidefinite: the matrix reformulation of the positive-definiteness of {lean}`charFun μ`. -/
theorem posSemidef_charFun : Matrix.PosSemidef fun x y : E => charFun μ (x - y) := by
  refine ⟨.ext fun x y => ?_, fun x => ?_⟩
  · rw [← neg_sub y x, charFun_neg, ← starRingEnd_apply]
  · simpa [Finsupp.sum, mul_right_comm] using
      charFun_sum_mul_conj_nonneg (μ := μ) x.support (fun i => conj (x i)) id

end TauCeti
