/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Algebra.Order.BigOperators.Indicator

set_option doc.verso true

/-!
# Bochner integrals of finite sums

Opposite integrals of integrable functions remain opposite after taking finite sums, the integral of
$`c - f` is $`c` times the mass minus $`\int f`, and the integral of a real linear combination
$`\sum_i w_i Y_i` is the dot product of $`w` with the vector of integrals, as is the mean of the
affine error $`\psi - c - \sum_i w_i Y_i` under a probability measure. Likewise the integral of a
bilinear expression $`F \cdot (A G)` is $`\sum_{i,j} A_{ij} \int F_i G_j`, and the expression stays
integrable when $`A` varies measurably with almost everywhere bounded entries. The step function
$`c + \sum_j a_j 1_{S_j}` on measurable sets $`S_j` is measurable, and under a finite measure it is
integrable with integral $`c \mu(\operatorname{univ}) + \sum_j a_j \mu(S_j)`; in particular, under a
probability measure the lower layer-cake step function
$`a + \sum_{j < k} h \mu(a + (j + 1) h \le g)` of an integrable $`g \ge a` is at most
$`\int g \, d\mu`.
-/

public section

namespace MeasureTheory

/-- Integrability and a signed integral identity are preserved under finite sums. -/
theorem integral_finsetSum_eq_neg_of_integral_eq_neg
    {A ι V : Type*} [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure A} {L R : ι → A → V} {s : Finset ι}
    (h : ∀ i ∈ s, Integrable (L i) μ ∧ Integrable (R i) μ ∧
      ∫ x, L i x ∂μ = -∫ x, R i x ∂μ) :
    Integrable (fun x ↦ ∑ i ∈ s, L i x) μ ∧
      Integrable (fun x ↦ ∑ i ∈ s, R i x) μ ∧
      ∫ x, ∑ i ∈ s, L i x ∂μ = -∫ x, ∑ i ∈ s, R i x ∂μ := by
  refine ⟨integrable_finsetSum _ fun i hi ↦ (h i hi).1,
    integrable_finsetSum _ fun i hi ↦ (h i hi).2.1, ?_⟩
  rw [integral_finsetSum _ fun i hi ↦ (h i hi).1,
    integral_finsetSum _ fun i hi ↦ (h i hi).2.1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ (h i hi).2.2

/-- Under a finite measure, the integral of $`c - f` is {lean}`μ.real Set.univ • c - ∫ ω, f ω ∂μ`.
-/
theorem integral_const_sub {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E}
    (hf : Integrable f μ) (c : E) : ∫ ω, (c - f ω) ∂μ = μ.real Set.univ • c - ∫ ω, f ω ∂μ := by
  rw [integral_sub (integrable_const c) hf, integral_const]

/-- Under a probability measure, the sum over {lean}`s` of the integrals of $`c - X_i` is
{lean}`s.card • c` minus the sum of the integrals of $`X_i`. -/
theorem sum_integral_const_sub {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → E} {s : Finset ι}
    (hX : ∀ i ∈ s, Integrable (X i) μ) (c : E) :
    ∑ i ∈ s, ∫ ω, (c - X i ω) ∂μ = s.card • c - ∑ i ∈ s, ∫ ω, X i ω ∂μ := by
  have hint (i : ι) (hi : i ∈ s) : ∫ ω, (c - X i ω) ∂μ = c - ∫ ω, X i ω ∂μ := by
    rw [integral_const_sub (hX i hi), probReal_univ, one_smul]
  rw [Finset.sum_congr rfl hint, Finset.sum_sub_distrib, Finset.sum_const]

/-- The integral of the linear combination $`\sum_i w_i Y_i` of integrable $`Y_i` is
$`w \cdot (\int Y_i)_i`. -/
theorem integral_sum_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hY : ∀ i, Integrable (Y i) P) (w : ι → ℝ) :
    ∫ ω, ∑ i, w i * Y i ω ∂P = w ⬝ᵥ fun i ↦ ∫ ω, Y i ω ∂P := by
  rw [integral_finsetSum _ fun i _ ↦ (hY i).const_mul (w i)]
  simp [dotProduct, integral_const_mul]

open scoped Matrix in
/-- If the entrywise products $`F_i G_j` are integrable, the integral of the bilinear expression
$`F \cdot (A G)` is $`\sum_{i,j} A_{ij} \int F_i G_j`. -/
theorem integral_dotProduct_mulVec {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n]
    {μ : Measure Ω} (A : Matrix m n ℝ) {F : Ω → m → ℝ} {G : Ω → n → ℝ}
    (h : ∀ i j, Integrable (fun ω ↦ F ω i * G ω j) μ) :
    ∫ ω, F ω ⬝ᵥ (A *ᵥ G ω) ∂μ = ∑ i, ∑ j, A i j * ∫ ω, F ω i * G ω j ∂μ := by
  have hij (i : m) (j : n) : Integrable (fun ω ↦ F ω i * (A i j * G ω j)) μ :=
    ((h i j).const_mul (A i j)).congr (ae_of_all _ fun ω ↦ by ring)
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)

open scoped Matrix in
/-- If the entrywise products $`F_i G_j` are integrable and the matrix $`A \omega` has a.e.-strongly
measurable entries almost everywhere bounded by {lean}`Λ`, then the bilinear expression
$`F \cdot (A G)` is integrable. -/
theorem integrable_dotProduct_mulVec {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n]
    {μ : Measure Ω} {A : Ω → Matrix m n ℝ} {Λ : ℝ}
    (hAm : ∀ i j, AEStronglyMeasurable (fun ω ↦ A ω i j) μ)
    (hA : ∀ᵐ ω ∂μ, ∀ i j, |A ω i j| ≤ Λ)
    {F : Ω → m → ℝ} {G : Ω → n → ℝ} (h : ∀ i j, Integrable (fun ω ↦ F ω i * G ω j) μ) :
    Integrable (fun ω ↦ F ω ⬝ᵥ (A ω *ᵥ G ω)) μ := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  exact ((h i j).bdd_mul (hAm i j) (hA.mono fun ω hω ↦ hω i j)).congr
    (ae_of_all _ fun ω ↦ by ring)

/-- Under a probability measure, the mean of the error $`\psi - c - \sum_i w_i Y_i` of an affine
predictor is $`\int \psi - c - w \cdot (\int Y_i)_i`. -/
theorem integral_sub_sub_sum_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} (hY : ∀ i, Integrable (Y i) P) {ψ : Ω → ℝ}
    (hψ : Integrable ψ P) (c : ℝ) (w : ι → ℝ) :
    ∫ ω, (ψ ω - c - ∑ i, w i * Y i ω) ∂P = (∫ ω, ψ ω ∂P) - c - w ⬝ᵥ fun i ↦ ∫ ω, Y i ω ∂P := by
  rw [integral_sub (f := fun ω ↦ ψ ω - c) (hψ.sub (integrable_const c))
      (integrable_finsetSum _ fun i _ ↦ (hY i).const_mul (w i)),
    integral_sub hψ (integrable_const c), integral_sum_mul hY]
  simp

/-- The step function $`c + \sum_j a_j 1_{S_j}` on measurable sets $`S_j` is measurable. -/
theorem measurable_const_add_sum_mul_indicator {Ω ι : Type*} [MeasurableSpace Ω] (c : ℝ)
    (s : Finset ι) (a : ι → ℝ) {S : ι → Set Ω} (hS : ∀ j ∈ s, MeasurableSet (S j)) :
    Measurable fun ω ↦ c + ∑ j ∈ s, a j * (S j).indicator 1 ω :=
  measurable_const.add <| Finset.measurable_sum s fun j hj ↦
    (measurable_const.indicator (hS j hj)).const_mul (a j)

/-- Under a finite measure, each summand $`a_j 1_{S_j}` of a step function on measurable sets is
integrable. -/
private theorem integrable_mul_indicator_one {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Finset ι) (a : ι → ℝ) {S : ι → Set Ω}
    (hS : ∀ j ∈ s, MeasurableSet (S j)) :
    ∀ j ∈ s, Integrable (fun ω ↦ a j * (S j).indicator (1 : Ω → ℝ) ω) μ := fun j hj ↦
  ((integrable_const (1 : ℝ)).indicator (hS j hj)).const_mul (a j)

/-- Under a finite measure, the step function $`c + \sum_j a_j 1_{S_j}` on measurable sets $`S_j` is
integrable. -/
theorem integrable_const_add_sum_mul_indicator {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (c : ℝ) (s : Finset ι) (a : ι → ℝ) {S : ι → Set Ω}
    (hS : ∀ j ∈ s, MeasurableSet (S j)) :
    Integrable (fun ω ↦ c + ∑ j ∈ s, a j * (S j).indicator 1 ω) μ :=
  (integrable_const c).add (integrable_finsetSum s (integrable_mul_indicator_one μ s a hS))

/-- Under a finite measure, the step function $`c + \sum_j a_j 1_{S_j}` on measurable sets $`S_j`
integrates to $`c \mu(\operatorname{univ}) + \sum_j a_j \mu(S_j)`. -/
theorem integral_const_add_sum_mul_indicator {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (c : ℝ) (s : Finset ι) (a : ι → ℝ) {S : ι → Set Ω}
    (hS : ∀ j ∈ s, MeasurableSet (S j)) :
    ∫ ω, (c + ∑ j ∈ s, a j * (S j).indicator 1 ω) ∂μ =
      c * μ.real Set.univ + ∑ j ∈ s, a j * μ.real (S j) := by
  have hint := integrable_mul_indicator_one μ s a hS
  rw [integral_add (integrable_const c) (integrable_finsetSum s hint), integral_const,
    integral_finsetSum s hint, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, integral_indicator_one (hS j hj)]

/-- Under a probability measure, the lower layer-cake step function of a measurable integrable
$`g \ge a` at the levels $`a + (j + 1) h` integrates to at most $`\int g \, d\mu`:
$`a + \sum_{j < k} h \mu(a + (j + 1) h \le g) \le \int g \, d\mu`. -/
theorem add_sum_mul_measureReal_le_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hgm : Measurable g) (hgi : Integrable g μ) {a h : ℝ}
    (ha : ∀ᵐ ω ∂μ, a ≤ g ω) (hh : 0 < h) (k : ℕ) :
    a + ∑ j ∈ Finset.range k, h * μ.real (g ⁻¹' Set.Ici (a + (j + 1) * h)) ≤ ∫ ω, g ω ∂μ := by
  have hS (j : ℕ) : MeasurableSet (g ⁻¹' Set.Ici (a + (j + 1) * h)) := hgm measurableSet_Ici
  have := integral_const_add_sum_mul_indicator μ a (Finset.range k) (fun _ ↦ h)
    fun j _ ↦ hS j
  rw [probReal_univ, mul_one] at this
  rw [← this]
  refine integral_mono_ae (integrable_const_add_sum_mul_indicator μ a _ _ fun j _ ↦ hS j) hgi
    (ha.mono fun ω hω ↦ ?_)
  have := TauCeti.add_sum_mul_indicator_preimage_Ici_le g ω hh k a
  rwa [max_eq_left hω] at this

end MeasureTheory
