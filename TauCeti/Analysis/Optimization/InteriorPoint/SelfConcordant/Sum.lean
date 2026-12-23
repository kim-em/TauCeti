/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Order.CompleteLattice.Finset
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted sums of self-concordant functions

If $`f(i)` is self-concordant on $`U(i)` and $`1 \le \alpha i` for every $`i` in a finite set $`s`,
then $`x \mapsto \sum_{i \in s} \alpha(i) \cdot f(i, x)` is self-concordant on
$`\bigcap i \in s, U i`. For $`s = \emptyset` the sum is the zero function on the whole space.

The proof combines two closure rules. For a sum the second derivatives add, and
$`a^{3 / 2} + b^{3 / 2} \le (a + b)^{3 / 2}` for $`a, b \ge 0` ({name}`Real.add_rpow_le_rpow_add`).
For a multiple $`c \cdot f` with $`1 \le c` the third derivative is multiplied by
$`c \le c^{3 / 2}`. The weight bound is needed: $`(-\log) / 4` is not self-concordant on
$`(0, \infty)`.

## Main results

* {forward}`TauCeti.SelfConcordantOn.add`: $`f + g` is self-concordant on $`U \cap V`.
* {forward}`TauCeti.SelfConcordantOn.const_mul`: $`c \cdot f` is self-concordant on $`U` for
  $`1 \le c`.
* {forward}`TauCeti.SelfConcordantOn.sum`: a weighted sum with weights at least $`1` is
  self-concordant on the intersection of the domains.

## References

* S. Boyd and L. Vandenberghe, _Convex Optimization_, Cambridge University Press, 2004, §9.6.2,
  p. 499.
* A. Nemirovski, _Interior Point Polynomial Time Methods in Convex Programming_, lecture notes,
  1996, Proposition 2.1.1 (ii), p. 19.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SelfConcordantOn

/-- The sum of a function that is self-concordant on {lean}`U` and a function that is
self-concordant on {lean}`V` is self-concordant on $`U \cap V`. -/
theorem add {f g : E → ℝ} {U V : Set E} (hf : SelfConcordantOn f U)
    (hg : SelfConcordantOn g V) : SelfConcordantOn (fun x ↦ f x + g x) (U ∩ V) where
  isOpen := hf.isOpen.inter hg.isOpen
  contDiffOn := (hf.contDiffOn.mono inter_subset_left).add (hg.contDiffOn.mono inter_subset_right)
  convexOn := (hf.convexOn.subset inter_subset_left (hf.convex.inter hg.convex)).add
    (hg.convexOn.subset inter_subset_right (hf.convex.inter hg.convex))
  abs_third_le x hx v := by
    have hfx := hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hx.1)
    have hgx := hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hx.2)
    -- At `x` both functions are `C³`, so their iterated derivatives of order `k ≤ 3` add.
    have hsplit (k : ℕ) (hk : k ≤ 3) : iteratedFDeriv ℝ k (fun x ↦ f x + g x) x (fun _ ↦ v) =
        iteratedFDeriv ℝ k f x (fun _ ↦ v) + iteratedFDeriv ℝ k g x (fun _ ↦ v) := by
      rw [← Pi.add_def, iteratedFDeriv_add_apply (hfx.of_le (by exact_mod_cast hk))
        (hgx.of_le (by exact_mod_cast hk)), add_apply]
    rw [hsplit 3 le_rfl, hsplit 2 (by norm_num)]
    grw [abs_add_le, hf.abs_third_le x hx.1 v, hg.abs_third_le x hx.2 v, ← mul_add,
      Real.add_rpow_le_rpow_add (hf.iteratedFDeriv_two_self_nonneg hx.1 v)
        (hg.iteratedFDeriv_two_self_nonneg hx.2 v) (by norm_num)]

/-- A multiple $`c \cdot f` of a self-concordant function {lean}`f` with $`1 \le c` is
self-concordant on the same set. -/
theorem const_mul {f : E → ℝ} {U : Set E} (hf : SelfConcordantOn f U) {c : ℝ} (hc : 1 ≤ c) :
    SelfConcordantOn (fun x ↦ c * f x) U where
  isOpen := hf.isOpen
  contDiffOn := contDiffOn_const.mul hf.contDiffOn
  convexOn := by simpa only [smul_eq_mul] using hf.convexOn.smul (zero_le_one.trans hc)
  abs_third_le x hx v := by
    have hfx := hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hx)
    have hc0 : 0 ≤ c := zero_le_one.trans hc
    have hB := hf.iteratedFDeriv_two_self_nonneg hx v
    simp only [← smul_eq_mul (a := c)]
    rw [iteratedFDeriv_const_smul_apply' (i := 3) (hfx.of_le (by norm_num)),
      iteratedFDeriv_const_smul_apply' (i := 2) (hfx.of_le (by norm_num))]
    simp only [smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc0, Real.mul_rpow hc0 hB]
    calc c * |iteratedFDeriv ℝ 3 f x (fun _ ↦ v)|
        ≤ c * (2 * iteratedFDeriv ℝ 2 f x (fun _ ↦ v) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hf.abs_third_le x hx v) hc0
      _ ≤ c ^ ((3 : ℝ) / 2) * (2 * iteratedFDeriv ℝ 2 f x (fun _ ↦ v) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hc (by norm_num))
            (mul_nonneg zero_le_two (Real.rpow_nonneg hB _))
      _ = _ := by ring

/-- *Weighted sums.* If $`f(i)` is self-concordant on $`U(i)` and $`1 \le \alpha i` for every
$`i \in s`, then $`x \mapsto \sum_{i \in s} \alpha(i) \cdot f(i, x)` is self-concordant on
{lean}`⋂ i ∈ s, U i`. -/
theorem sum {κ : Type*} (s : Finset κ) {f : κ → E → ℝ} {U : κ → Set E} {α : κ → ℝ}
    (hf : ∀ i ∈ s, SelfConcordantOn (f i) (U i)) (hα : ∀ i ∈ s, 1 ≤ α i) :
    SelfConcordantOn (fun x ↦ ∑ i ∈ s, α i * f i x) (⋂ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (0 : E →L[ℝ] ℝ).selfConcordantOn_add_const 0 isOpen_univ convex_univ
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.set_biInter_insert]
    have hs := s.mem_insert_self i
    exact ((hf i hs).const_mul (hα i hs)).add (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      fun j hj ↦ hα j (Finset.mem_insert_of_mem hj))

end SelfConcordantOn

end TauCeti
