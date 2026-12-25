/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Function.Floor
import scripts.DocRoles

set_option doc.verso true

/-!
# Measures of integer slabs

The measure of a null-measurable set is the sum of its measures in the integer slabs of
a measurable real-valued function ({forward}`TauCeti.measure_eq_tsum_inter_preimage_Ico`).
A function constant on each integer unit interval has Lebesgue integral equal to the sum
of its values at the integers ({forward}`TauCeti.lintegral_eq_tsum_intCast_of_constant_on_Ico`).
For any set function, this gives a sum over integer superlevel sets
({forward}`TauCeti.lintegral_setOf_lt_intCast_eq_tsum`).

On $`(0, \infty)` the cells are $`(m, m + 1]` for $`m : \mathbb{N}`, the sets where
$`\lceil x\rceil_+ = m + 1` ({forward}`TauCeti.mem_Ioc_natCast_iff_ceil_eq`): an integral over
$`(0, \infty)` is the sum of the integrals over these cells
({forward}`TauCeti.setLIntegral_Ioi_eq_tsum_Ioc`), and also the sum of the integrals over the cells
$`[m, m + 1)` ({forward}`TauCeti.setLIntegral_Ioi_eq_tsum_Ico`). The step function
{forward_lean}`TauCeti.stepOfSeq a` of a sequence $`a` equals $`a(m)` on $`(m, m + 1]` and $`a(0)`
on $`(-\infty, 0]`, and $`\int_0^\infty g(\operatorname{stepOfSeq}(a, x))\,dx = \sum_m g(a(m))`
({forward}`TauCeti.setLIntegral_Ioi_stepOfSeq`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The measure of {lean}`T` is the sum of the measures of its slices $`m \le f x < m + 1`, for
$`m \in \mathbb{Z}`. -/
theorem measure_eq_tsum_inter_preimage_Ico {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) {T : Set α} (hT : NullMeasurableSet T μ) :
    μ T = ∑' m : ℤ, μ (T ∩ f ⁻¹' Ico (m : ℝ) (m + 1)) := by
  rw [← measure_iUnion₀, ← inter_iUnion, ← preimage_iUnion, iUnion_Ico_intCast ℝ, preimage_univ,
    inter_univ]
  · exact fun m m' h ↦ ((pairwise_disjoint_Ico_intCast ℝ h).preimage f).aedisjoint.mono
      inter_subset_right inter_subset_right
  · exact fun m ↦ hT.inter ((hf measurableSet_Ico).nullMeasurableSet)

/-- A function constant on each integer unit interval has Lebesgue integral equal to the
sum of its values at the integers. No measurability assumption is needed. -/
theorem lintegral_eq_tsum_intCast_of_constant_on_Ico {f : ℝ → ℝ≥0∞}
    (hf : ∀ (n : ℤ) (t : ℝ), t ∈ Ico (n : ℝ) (n + 1) → f t = f n) :
    ∫⁻ t, f t = ∑' n : ℤ, f n := by
  rw [← setLIntegral_univ, ← iUnion_Ico_intCast ℝ,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) (pairwise_disjoint_Ico_intCast ℝ)]
  refine tsum_congr fun n ↦ ?_
  rw [setLIntegral_congr_fun measurableSet_Ico (fun t ht ↦ hf n t ht),
    setLIntegral_const, Real.volume_Ico]
  simp

/-- For an integer-valued height and any set function, the Lebesgue integral over real
superlevel sets equals the sum over integer superlevel sets $`\{x \mid n < m(x)\}`. -/
theorem lintegral_setOf_lt_intCast_eq_tsum {E : Type*} (m : E → ℤ)
    (F : Set E → ℝ≥0∞) :
    ∫⁻ t, F {x | t < (m x : ℝ)} = ∑' n : ℤ, F {x | n < m x} := by
  calc
    _ = ∑' n : ℤ, F {x | (n : ℝ) < (m x : ℝ)} :=
      lintegral_eq_tsum_intCast_of_constant_on_Ico fun n t ht ↦ by
        have hsets : {x | t < (m x : ℝ)} = {x | n < m x} := by
          ext x
          simp only [mem_ofPred_eq, ← Int.floor_lt, Int.floor_eq_on_Ico n t ht]
        rw [hsets]
        simp only [Int.cast_lt]
    _ = _ := tsum_congr fun n ↦ by simp only [Int.cast_lt]

/-- A constant has integral {lean}`c` over a half-open interval of length one. -/
theorem setLIntegral_Ioc_add_one_const (a : ℝ) (c : ℝ≥0∞) : ∫⁻ _ in Ioc a (a + 1), c = c := by
  rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]

/-- A constant has integral {lean}`c` over a half-open interval of length one. -/
theorem setLIntegral_Ico_add_one_const (a : ℝ) (c : ℝ≥0∞) : ∫⁻ _ in Ico a (a + 1), c = c := by
  rw [setLIntegral_const, Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]

/-- The cell $`(m, m + 1]` is the set where $`\lceil x\rceil_+ = m + 1`. -/
theorem mem_Ioc_natCast_iff_ceil_eq {x : ℝ} {m : ℕ} :
    x ∈ Ioc (m : ℝ) (m + 1) ↔ ⌈x⌉₊ = m + 1 := by
  rw [Nat.ceil_eq_iff (by omega : m + 1 ≠ 0)]
  simp only [Nat.add_sub_cancel, Nat.cast_add_one, mem_Ioc]

/-- An integral over $`(0, \infty)` is the sum of the integrals over the cells $`(m, m + 1]`. -/
theorem setLIntegral_Ioi_eq_tsum_Ioc (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, f x = ∑' m : ℕ, ∫⁻ x in Ioc (m : ℝ) (m + 1), f x := by
  have hU : ⋃ m : ℕ, Ioc (m : ℝ) (m + 1) = Ioi 0 := by
    ext x
    simp only [mem_iUnion, mem_Ioc_natCast_iff_ceil_eq, mem_Ioi]
    rw [← Nat.ceil_pos]
    exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ m.succ_pos, fun h ↦ ⟨⌈x⌉₊ - 1, (Nat.sub_add_cancel h).symm⟩⟩
  have hd : Pairwise fun m n : ℕ ↦ Disjoint (Ioc (m : ℝ) (m + 1)) (Ioc (n : ℝ) (n + 1)) :=
    fun m n hmn ↦
    disjoint_left.2 fun x hm hn ↦ hmn <| by
      rw [mem_Ioc_natCast_iff_ceil_eq] at hm hn
      omega
  rw [← hU, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hd]

/-- An integral over $`(0, \infty)` is the sum of the integrals over the cells $`[m, m + 1)`: their
union is $`[0, \infty)`, which differs from $`(0, \infty)` by a null set. -/
theorem setLIntegral_Ioi_eq_tsum_Ico (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, f x = ∑' m : ℕ, ∫⁻ x in Ico (m : ℝ) (m + 1), f x := by
  have hU : ⋃ m : ℕ, Ico (m : ℝ) (m + 1) = Ici 0 := by
    ext x
    simp only [mem_iUnion, mem_Ico, mem_Ici]
    exact ⟨fun ⟨m, hm, _⟩ ↦ m.cast_nonneg.trans hm,
      fun hx ↦ ⟨⌊x⌋₊, Nat.floor_le hx, Nat.lt_floor_add_one x⟩⟩
  have hd : Pairwise fun m n : ℕ ↦ Disjoint (Ico (m : ℝ) (m + 1)) (Ico (n : ℝ) (n + 1)) :=
    fun m n hmn ↦ disjoint_left.2 fun x hm hn ↦ hmn <| by
      have h₁ : (m : ℝ) < n + 1 := hm.1.trans_lt hn.2
      have h₂ : (n : ℝ) < m + 1 := hn.1.trans_lt hm.2
      norm_cast at h₁ h₂
      omega
  rw [setLIntegral_congr Ioi_ae_eq_Ici, ← hU, lintegral_iUnion (fun _ ↦ measurableSet_Ico) hd]

/-- The step function of a sequence {lean}`a`, equal to $`a(m)` on the cell $`(m, m + 1]`; its value
on $`(-\infty, 0]` is {lean}`a 0`. -/
noncomputable def stepOfSeq {α : Type*} (a : ℕ → α) (x : ℝ) : α := a (⌈x⌉₊ - 1)

/-- The defining formula of {name}`TauCeti.stepOfSeq`. -/
theorem stepOfSeq_def {α : Type*} (a : ℕ → α) (x : ℝ) : stepOfSeq a x = a (⌈x⌉₊ - 1) := (rfl)

/-- The step function of {lean}`a` equals {lean}`a 0` on $`(-\infty, 0]`. -/
@[simp]
theorem stepOfSeq_of_nonpos {α : Type*} (a : ℕ → α) {x : ℝ} (hx : x ≤ 0) :
    stepOfSeq a x = a 0 := by
  rw [stepOfSeq_def, Nat.ceil_eq_zero.2 hx, Nat.zero_sub]

/-- The step function of {lean}`a` equals {lean}`a m` on the cell $`(m, m + 1]`. -/
theorem stepOfSeq_of_mem {α : Type*} {a : ℕ → α} {m : ℕ} {x : ℝ}
    (hx : x ∈ Ioc (m : ℝ) (m + 1)) : stepOfSeq a x = a m := by
  rw [stepOfSeq_def, mem_Ioc_natCast_iff_ceil_eq.1 hx, Nat.add_sub_cancel]

grind_pattern stepOfSeq_of_mem => stepOfSeq a x, x ∈ Ioc (m : ℝ) (m + 1)

/-- The step function of {lean}`a` takes the value {lean}`a m` at $`m + 1`. -/
@[simp]
theorem stepOfSeq_natCast_add_one {α : Type*} (a : ℕ → α) (m : ℕ) :
    stepOfSeq a (m + 1) = a m :=
  stepOfSeq_of_mem (right_mem_Ioc.2 (lt_add_one _))

/-- Two sequences have equal step functions exactly when they are equal. -/
@[simp]
theorem stepOfSeq_inj {α : Type*} {a b : ℕ → α} : stepOfSeq a = stepOfSeq b ↔ a = b := by
  refine ⟨fun h ↦ funext fun m ↦ ?_, fun h ↦ congrArg stepOfSeq h⟩
  simpa only [stepOfSeq_natCast_add_one] using congrFun h ((m : ℝ) + 1)

/-- Taking the step function of a sequence commutes with postcomposition. -/
theorem stepOfSeq_comp {α β : Type*} (g : α → β) (a : ℕ → α) :
    stepOfSeq (g ∘ a) = g ∘ stepOfSeq a := by
  ext x
  simp only [stepOfSeq_def, Function.comp_apply]

/-- The step function of a sequence is measurable. -/
@[fun_prop]
theorem measurable_stepOfSeq {α : Type*} [MeasurableSpace α] (a : ℕ → α) :
    Measurable (stepOfSeq a) :=
  (measurable_from_nat (f := fun k ↦ a (k - 1))).comp Nat.measurable_ceil

/-- The integral over $`(0, \infty)` of a function of the step function of {lean}`a` is the sum of
its values at the terms of {lean}`a`:
$`\int_0^\infty g(\operatorname{stepOfSeq}(a, x))\,dx = \sum_m g(a(m))`. -/
theorem setLIntegral_Ioi_stepOfSeq {α : Type*} (a : ℕ → α) (g : α → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, g (stepOfSeq a x) = ∑' m, g (a m) := by
  rw [setLIntegral_Ioi_eq_tsum_Ioc]
  refine tsum_congr fun m ↦ ?_
  rw [setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [stepOfSeq_of_mem hx],
    setLIntegral_Ioc_add_one_const]

end TauCeti
