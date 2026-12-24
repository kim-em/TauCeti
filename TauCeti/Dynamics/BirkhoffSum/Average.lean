/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.AffineOn
import TauCeti.Dynamics.BirkhoffSum.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Identities, a limit and convex sets for Birkhoff averages

Complements {module}`Mathlib.Dynamics.BirkhoffSum.Average` with function-level and pointwise
expressions for {name}`birkhoffAverage`, its value at periodic points, a reindexed form of its
pointwise limit, the fact that Birkhoff averages of points of a convex set stay in that set, and the
action of an affine self-map of a convex set on Birkhoff averages, requiring no normed structure or
measure theory. An affine self-map of a convex set $`K` is a map $`T : K \to K` with
$`T (a \cdot x + b \cdot y) = a \cdot T x + b \cdot T y` in $`E` for $`x, y \in K` and $`a, b \ge 0`
with $`a + b = 1`, as in {module}`TauCeti.Analysis.Convex.AffineOn`.

## Main results

* {forward}`TauCeti.birkhoffAverage_eq_smul_sum_comp_iterate` — expresses
  $`\operatorname{birkhoffAverage}(R, T, f, n)` as
  $`(n : R)^{-1} \cdot \sum_{k=0}^{n-1} f \circ T^{k}`.
* {forward}`TauCeti.birkhoffAverage_apply_eq_sum_smul` — expresses
  $`\operatorname{birkhoffAverage}(R, T, f, n, x)` as
  $`\sum_{k=0}^{n-1} (n : R)^{-1} \cdot f(T^{k}(x))`.
* {forward}`TauCeti.tendsto_inv_add_smul_birkhoffSum` — if the Birkhoff averages at $`x` converge,
  so do the Birkhoff sums $`\operatorname{birkhoffSum}(T, f, M, x)` divided by $`M + N` instead of
  $`M`.
* {forward}`Function.IsPeriodicPt.birkhoffAverage_mul` — at a point of period $`m`, the Birkhoff
  averages of length $`m \cdot n` are all the average over one period.
* {forward}`Convex.birkhoffAverage_mem` — if $`g (f^k x)` lies in a convex set $`C` for every
  $`k < n` and $`n \ne 0`, then $`\operatorname{birkhoffAverage}(\mathbb{k}, f, g, n, x) \in C`.
* {forward}`TauCeti.apply_birkhoffAverage_of_affine` — an affine self-map $`T` of a convex set sends
  the Birkhoff average of the orbit of $`x` to the Birkhoff average of the orbit of $`T(x)`.
-/

public section

open Filter Topology

namespace TauCeti

/-- Function-level formula for a Birkhoff average as a scaled sum of composed iterates. -/
theorem birkhoffAverage_eq_smul_sum_comp_iterate {R Ω M : Type*} [DivisionSemiring R]
    [AddCommMonoid M] [Module R M] (T : Ω → Ω) (f : Ω → M) (n : ℕ) :
    birkhoffAverage R T f n = (n : R)⁻¹ • ∑ k ∈ Finset.range n, f ∘ T^[k] := by
  ext x
  simp [birkhoffAverage, birkhoffSum, Finset.sum_apply]

/-- Pointwise formula for a Birkhoff average as a sum of the orbit values with the equal weights
$`(n : R)^{-1}`. -/
theorem birkhoffAverage_apply_eq_sum_smul {R Ω M : Type*} [DivisionSemiring R]
    [AddCommMonoid M] [Module R M] (T : Ω → Ω) (f : Ω → M) (n : ℕ) (x : Ω) :
    birkhoffAverage R T f n x = ∑ k ∈ Finset.range n, (n : R)⁻¹ • f (T^[k] x) := by
  rw [birkhoffAverage, birkhoffSum, Finset.smul_sum]

/-- If the Birkhoff averages of {lean}`f` at {lean}`x` converge to {lean}`c`, so do the Birkhoff
sums $`\operatorname{birkhoffSum}(T, f, M, x)` divided by $`M + N` for a fixed {lean}`N`. -/
theorem tendsto_inv_add_smul_birkhoffSum {Ω M : Type*} [AddCommMonoid M] [Module ℝ M]
    [TopologicalSpace M] [ContinuousSMul ℝ M] {T : Ω → Ω} {f : Ω → M} {x : Ω} {c : M} (N : ℕ)
    (hf : Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ ((n + N : ℕ) : ℝ)⁻¹ • birkhoffSum T f n x) atTop (𝓝 c) := by
  have h := (tendsto_natCast_div_add_atTop (N : ℝ)).smul hf
  rw [one_smul] at h
  refine h.congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [birkhoffSum]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [birkhoffAverage, smul_smul, Nat.cast_add]
  congr 1
  field_simp

/-- At a point of period {lean}`m`, the Birkhoff average of length $`m \cdot n`, for $`n \ne 0`, is
the Birkhoff average over one period. -/
theorem _root_.Function.IsPeriodicPt.birkhoffAverage_mul {R α M : Type*} [DivisionSemiring R]
    [AddCommMonoid M] [Module R M] {f : α → α} {m : ℕ} {x : α} (hx : Function.IsPeriodicPt f m x)
    (g : α → M) {n : ℕ} (hn : (n : R) ≠ 0) :
    birkhoffAverage R f g (m * n) x = birkhoffAverage R f g m x := by
  rw [birkhoffAverage, ← birkhoffSum_iterate_birkhoffSum, hx.birkhoffSum_eq, Nat.mul_comm m n]
  simp [birkhoffAverage, ← Nat.cast_smul_eq_nsmul R, mul_smul, hn]

end TauCeti

/-- A Birkhoff average of points of a convex set lies in that set: if $`g (f^k x) \in C` for every
$`k < n` and $`n \ne 0`, then {lean}`birkhoffAverage 𝕜 f g n x ∈ C`. -/
theorem Convex.birkhoffAverage_mem {𝕜 E α : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {C : Set E} (hC : Convex 𝕜 C)
    {f : α → α} {g : α → E} {n : ℕ} (hn : n ≠ 0) {x : α} (h : ∀ k < n, g (f^[k] x) ∈ C) :
    birkhoffAverage 𝕜 f g n x ∈ C := by
  rw [TauCeti.birkhoffAverage_apply_eq_sum_smul]
  exact hC.sum_mem (fun _ _ ↦ by positivity) (by simp [Nat.cast_ne_zero.2 hn])
    fun k hk ↦ h k (Finset.mem_range.1 hk)

namespace TauCeti

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {K : Set E} {hKc : Convex 𝕜 K}

/-- An affine self-map {lean}`T` of a convex set {lean}`K`, one satisfying the two-point identity
{lean}`haff`, sends the Birkhoff average of the orbit of {lean}`x` to the Birkhoff average of the
orbit of {lean}`T x`: if {lean}`(y : E) = birkhoffAverage 𝕜 T (↑) n x` with $`n \ne 0`, then
{lean}`(T y : E) = birkhoffAverage 𝕜 T (↑) n (T x)`. -/
theorem apply_birkhoffAverage_of_affine {T : K → K}
    (haff : ∀ (x y : K) (a b : 𝕜) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      (T ⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : E) =
        a • (T x : E) + b • (T y : E))
    {n : ℕ} (hn : n ≠ 0) {x y : K} (hy : (y : E) = birkhoffAverage 𝕜 T Subtype.val n x) :
    (T y : E) = birkhoffAverage 𝕜 T Subtype.val n (T x) := by
  rw [← birkhoffAverage_comp_apply, birkhoffAverage_apply_eq_sum_smul]
  simp only [Function.comp_apply]
  exact apply_eq_sum_smul_of_affine haff _ (fun _ _ ↦ by positivity)
    (by simp [Nat.cast_ne_zero.2 hn]) (hy.trans (birkhoffAverage_apply_eq_sum_smul ..))

end TauCeti
