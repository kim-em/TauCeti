/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Topology and continuous homomorphisms in $`\mathbb{R}\ge0`

The real half-line $`[0, \infty)` is isometric to $`\mathbb{R}\ge0`
({forward}`NNReal.isometryEquivFromIciZero`).

For $`0 < c`, the maps $`t \mapsto (c + t)^{-1}` and $`t \mapsto t \cdot (c + t)^{-1}` are
continuous on $`\mathbb{R}\ge0` ({forward}`NNReal.continuous_inv_add`,
{forward}`NNReal.continuous_mul_inv_add`).

The truncation {name}`Real.toNNReal` maps $`\mathcal{N}[>] 0` into $`\mathcal{N}[\ne] 0`
({forward}`Real.tendsto_toNNReal_nhdsGT_zero_nhdsNE`), so a limit as a nonnegative scale
$`\gamma \to 0` with $`\gamma \ne 0` can be read off along a real parameter $`y \to 0^+`.

A homomorphism from a group to $`\mathbb{R}\ge0` that is bounded on a subgroup is trivial there
({forward}`MonoidHom.eq_one_of_mem_of_forall_le`); in particular a continuous homomorphism from a
topological group to $`\mathbb{R}\ge0` is trivial on every compact subgroup
({forward}`MonoidHom.eq_one_of_mem_of_isCompact`).

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter
open scoped NNReal Topology

namespace NNReal

/-- The isometry from the nonnegative real half-line to $`\mathbb{R}\ge0`. -/
def isometryEquivFromIciZero : Set.Ici (0 : ℝ) ≃ᵢ ℝ≥0 where
  toFun s := ⟨s.val, s.property⟩
  invFun t := ⟨(t : ℝ), t.coe_nonneg⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Nonneg.ext rfl
  isometry_toFun := Isometry.of_dist_eq fun s t ↦
    (isometry_coe.dist_eq _ _).symm.trans (isometry_subtypeVal.dist_eq s t)

/-- The forward isometry keeps the underlying real number. -/
@[simp] theorem coe_isometryEquivFromIciZero (s : Set.Ici (0 : ℝ)) :
    (isometryEquivFromIciZero s : ℝ) = (s : ℝ) :=
  (rfl)

/-- The inverse isometry keeps the underlying real number. -/
@[simp] theorem coe_isometryEquivFromIciZero_symm (t : ℝ≥0) :
    (isometryEquivFromIciZero.symm t : ℝ) = (t : ℝ) :=
  (rfl)

/-- For a positive $`c : \mathbb{R}\ge0`, the shifted reciprocal $`t \mapsto (c + t)^{-1}` is
continuous on $`\mathbb{R}\ge0`. -/
@[fun_prop]
theorem continuous_inv_add {c : ℝ≥0} (hc : 0 < c) :
    Continuous (fun t : ℝ≥0 ↦ (c + t)⁻¹) :=
  (continuous_const.add continuous_id).inv₀ fun t ↦ (add_pos_of_pos_of_nonneg hc t.val_nonneg).ne'

/-- For a positive $`c : \mathbb{R}\ge0`, the bounded rational map $`t \mapsto t \cdot (c + t)^{-1}`
is continuous on $`\mathbb{R}\ge0`. -/
@[fun_prop]
theorem continuous_mul_inv_add {c : ℝ≥0} (hc : 0 < c) :
    Continuous (fun t : ℝ≥0 ↦ t * (c + t)⁻¹) :=
  continuous_id.mul (continuous_inv_add hc)

end NNReal

/-- As $`y \to 0^+` in $`\mathbb{R}`, {name}`Real.toNNReal` of $`y` tends to $`0` in
$`\mathbb{R}\ge0` while staying nonzero. -/
theorem Real.tendsto_toNNReal_nhdsGT_zero_nhdsNE :
    Tendsto Real.toNNReal (𝓝[>] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨(continuous_real_toNNReal.tendsto' 0 0 (by simp)).mono_left
    nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ hy ↦ (Real.toNNReal_pos.2 hy).ne'⟩

/-- A homomorphism {lean}`f : H →* ℝ≥0` that is bounded on a subgroup {lean}`K` is $`1` on
{lean}`K`: a value {lean}`f k > 1` would have the unbounded powers $`f (k^n)`, and
{lean}`f k * f k⁻¹ = 1`. -/
theorem MonoidHom.eq_one_of_mem_of_forall_le {H : Type*} [Group H] (f : H →* ℝ≥0)
    {K : Subgroup H} {M : ℝ≥0} (hM : ∀ k ∈ K, f k ≤ M) {k : H} (hk : k ∈ K) : f k = 1 := by
  have h_le (x : H) (hx : x ∈ K) : f x ≤ 1 := by
    by_contra! h_gt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h_gt
    exact (hM _ (pow_mem hx n)).not_gt (by rwa [map_pow])
  refine le_antisymm (h_le k hk) ?_
  calc 1 = f k * f k⁻¹ := by rw [← map_mul, mul_inv_cancel, map_one]
    _ ≤ f k * 1 := by gcongr; exact h_le _ (inv_mem hk)
    _ = f k := mul_one _

/-- A continuous homomorphism {lean}`f : H →* ℝ≥0` is trivial on every compact subgroup: its image
is compact, hence bounded ({name}`MonoidHom.eq_one_of_mem_of_forall_le`). -/
theorem MonoidHom.eq_one_of_mem_of_isCompact {H : Type*} [Group H] [TopologicalSpace H]
    (f : H →* ℝ≥0) (hf : Continuous f) {K : Subgroup H} (hK : IsCompact (K : Set H)) {k : H}
    (hk : k ∈ K) : f k = 1 := by
  obtain ⟨M, hM⟩ := (hK.image hf).isBounded.bddAbove
  exact f.eq_one_of_mem_of_forall_le (fun x hx ↦ hM ⟨x, hx, rfl⟩) hk
