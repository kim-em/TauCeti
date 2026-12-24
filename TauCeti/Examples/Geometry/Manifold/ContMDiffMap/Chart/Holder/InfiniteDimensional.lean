/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Holder.Inclusion
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Compact inclusions of Hölder spaces need finite-dimensional values

Let $`A` be a compact chart atlas of a nonempty manifold $`M` and
$`F = \mathcal{l}^2(\mathbb{N}, \mathbb{R})`. The constant maps $`u_n` with value the $`n`th unit
vector $`e_n` of $`\mathcal{l}^2` have $`C^{k,\alpha}_A` norm $`1`
({forward (full := TauCeti.Examples.HolderInfiniteDim.norm_constUnit)}`Examples.HolderInfiniteDim.norm_constUnit`)
and pairwise finite-atlas $`C^k` distance $`\sqrt{2}`
({forward (full := TauCeti.Examples.HolderInfiniteDim.finiteAtlasSeminorm_constUnit_sub)}`Examples.HolderInfiniteDim.finiteAtlasSeminorm_constUnit_sub`),
which is also their distance in every $`C^{k,\beta}_A(M, \mathcal{l}^2)`
({forward (full := TauCeti.Examples.HolderInfiniteDim.norm_constUnit_sub)}`Examples.HolderInfiniteDim.norm_constUnit_sub`).
So no subsequence converges, and for $`\beta \le \alpha` the inclusion
$`C^{k,\alpha}_A(M, \mathcal{l}^2) \to C^{k,\beta}_A(M, \mathcal{l}^2)` is not a compact operator
({forward (full := TauCeti.Examples.HolderInfiniteDim.not_isCompactOperator_inclusionL)}`Examples.HolderInfiniteDim.not_isCompactOperator_inclusionL`):
the compactness of the inclusion for $`\beta < \alpha` needs finite-dimensional values.

The computation rests on the norm of a constant map: for nonempty $`M`, the constant map with value
$`c` has $`C^{k,\alpha}_A` norm and finite-atlas $`C^k` norm $`\|c\|`
({name}`TauCeti.CompactChartAtlas.CkHolderSpace.norm_const`,
{name}`ContMDiffMap.finiteAtlasSeminorm_const`).
-/

public section

open Set Filter Topology
open scoped Manifold NNReal lp

namespace TauCeti.Examples.HolderInfiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (A : CompactChartAtlas I M) (k : ℕ) (α : ℝ≥0) [IsManifold I k M]

/-- The {lean}`n`th unit vector of $`\mathcal{l}^2(\mathbb{N}, \mathbb{R})`. -/
noncomputable abbrev unitVec (n : ℕ) : ℓ²(ℕ, ℝ) := lp.single 2 n (1 : ℝ)

/-- Distinct unit vectors of $`\mathcal{l}^2(\mathbb{N}, \mathbb{R})` are at distance $`\sqrt{2}`.
-/
theorem norm_unitVec_sub {n m : ℕ} (hnm : n ≠ m) : ‖unitVec n - unitVec m‖ = √2 := by
  have hinner : inner ℝ (unitVec n) (unitVec m) = 0 := by
    rw [lp.inner_single_left, lp.single_apply_ne 2 m _ hnm, inner_zero_right]
  rw [norm_sub_eq_sqrt_iff_real_inner_eq_zero.2 hinner, lp.norm_single (by norm_num),
    lp.norm_single (by norm_num), norm_one]
  norm_num

/-- The constant map $`u_n` with value the {lean}`n`th unit vector of
$`\mathcal{l}^2(\mathbb{N}, \mathbb{R})`. -/
noncomputable def constUnit (n : ℕ) : A.CkHolderSpace k α ℓ²(ℕ, ℝ) :=
  CompactChartAtlas.CkHolderSpace.const A k α (unitVec n)

/-- *The maps $`u_n` have norm $`1`* in $`C^{k,\alpha}_A(M, \mathcal{l}^2)`. -/
theorem norm_constUnit [Nonempty M] (n : ℕ) : ‖constUnit A k α n‖ = 1 := by
  rw [constUnit, CompactChartAtlas.CkHolderSpace.norm_const, lp.norm_single (by norm_num),
    norm_one]

/-- *The maps $`u_n` are pairwise at finite-atlas $`C^k` distance $`\sqrt{2}`.* -/
theorem finiteAtlasSeminorm_constUnit_sub [Nonempty M] {n m : ℕ} (hnm : n ≠ m) :
    ContMDiffMap.finiteAtlasSeminorm A.center A.piece k le_rfl
      (CompactChartAtlas.CkHolderSpace.toContMDiffMap A k α ℓ²(ℕ, ℝ)
        (constUnit A k α n - constUnit A k α m)) = √2 := by
  rw [constUnit, constUnit, CompactChartAtlas.CkHolderSpace.const_sub,
    CompactChartAtlas.CkHolderSpace.toContMDiffMap_const,
    ContMDiffMap.finiteAtlasSeminorm_const A.piece_cover, norm_unitVec_sub hnm]

/-- The maps $`u_n` are pairwise at distance $`\sqrt{2}` in $`C^{k,\beta}_A(M, \mathcal{l}^2)` for
every $`\beta`. -/
theorem norm_constUnit_sub [Nonempty M] {n m : ℕ} (hnm : n ≠ m) :
    ‖constUnit A k α n - constUnit A k α m‖ = √2 := by
  rw [constUnit, constUnit, CompactChartAtlas.CkHolderSpace.const_sub,
    CompactChartAtlas.CkHolderSpace.norm_const, norm_unitVec_sub hnm]

/-- *The inclusion $`C^{k,\alpha}_A(M, \mathcal{l}^2) \to C^{k,\beta}_A(M, \mathcal{l}^2)` is not
compact* on a nonempty manifold, for any $`\beta \le \alpha`. -/
theorem not_isCompactOperator_inclusionL [Nonempty M] {β : ℝ≥0} (hβα : β ≤ α) :
    ¬ IsCompactOperator (CompactChartAtlas.CkHolderSpace.inclusionL A k ℓ²(ℕ, ℝ) hβα) := by
  -- The images of the bounded sequence `u_n` are pairwise at distance `√2`.
  rintro ⟨K, hK, hK0⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hK0
  -- The points `(ε / 2) • u_n` lie in the ball, so their images lie in `K`.
  set v : ℕ → A.CkHolderSpace k β ℓ²(ℕ, ℝ) := fun n ↦
    CompactChartAtlas.CkHolderSpace.inclusionL A k ℓ²(ℕ, ℝ) hβα ((ε / 2) • constUnit A k α n)
  have hvK (n : ℕ) : v n ∈ K := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_constUnit, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith)
  have hv (n : ℕ) : v n = (ε / 2) • constUnit A k β n := by
    simp only [v, constUnit, map_smul, CompactChartAtlas.CkHolderSpace.inclusionL_const]
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hvK
  have hdist : Tendsto (fun n ↦ dist (v (φ n)) (v (φ (n + 1)))) atTop (𝓝 0) := by
    simpa using (hlim.dist (hlim.comp (tendsto_add_atTop_nat 1)))
  have hconst (n : ℕ) : dist (v (φ n)) (v (φ (n + 1))) = ε / 2 * √2 := by
    rw [dist_eq_norm, hv, hv, ← smul_sub, norm_smul,
      norm_constUnit_sub A k β (hφ.injective.ne (Nat.succ_ne_self n).symm), Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  simp only [hconst, tendsto_const_nhds_iff] at hdist
  have : 0 < ε / 2 * √2 := by positivity
  exact this.ne' hdist

end TauCeti.Examples.HolderInfiniteDim
