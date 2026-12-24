/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Topology.Covering.Convex
import scripts.DocRoles

set_option doc.verso true

/-!
# The distance of the flat torus

The distance of the flat torus $`\mathbb{R}^n / \mathbb{Z}^n` ({forward_lean}`TauCeti.FlatTorus n`)
is the Riemannian distance of its flat metric. This file computes it from the Euclidean distance of
$`\mathbb{R}^n`: the distance from $`\pi x` to $`\pi y` is the least Euclidean distance from $`x` to
a point over $`\pi y`,

$`d(\pi(x), \pi(y)) = \min \{\|x - z\| \mid \pi(z) = \pi(y)\} = \min \{\|x - y - l\| \mid l \in \mathbb{Z}^n\}`

({forward}`TauCeti.FlatTorus.exists_mk_eq_and_dist_eq`). The projection $`\pi` is a local Riemannian
isometry, so it does not increase distances ({forward}`TauCeti.FlatTorus.dist_mk_mk_le`). Conversely
a $`C^1` curve from $`\pi x` to $`\pi y` lifts through the covering $`\pi` to a $`C^1` curve of the
same length from $`x` to a point over $`\pi y`, whose length is at least its displacement.

Since every nonzero vector of $`\mathbb{Z}^n` has norm at least one, two points of $`\mathbb{R}^n`
at distance less than $`1` with the same image are equal
({forward}`TauCeti.FlatTorus.eq_of_mk_eq_of_dist_lt_one`), and the projection is an isometry on
pairs at distance at most $`1 / 2` ({forward}`TauCeti.FlatTorus.dist_mk_mk_of_dist_le`).

## Main results

* {forward}`TauCeti.FlatTorus.dist_mk_mk_le`: the projection does not increase distances.
* {forward}`TauCeti.FlatTorus.exists_mk_eq_and_dist_eq`: the distance from $`\pi x` to $`\pi y` is
  attained as the Euclidean distance from $`x` to some point over $`\pi y`.
* {forward}`TauCeti.FlatTorus.dist_mk_mk_of_dist_le`: the projection preserves distances at most
  $`1 / 2`.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (Riemannian coverings) and Chapter 6 (lengths and distances).
-/

public section

open Bundle Manifold Metric Set
open scoped ENNReal Manifold

namespace TauCeti.FlatTorus

variable {n : ℕ}

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

/-- The projection $`\pi : \mathbb{R}^n \to \mathbb{R}^n / \mathbb{Z}^n` does not increase extended
distances. -/
theorem edist_mk_mk_le (x y : ℝ^n) : edist (mk x) (mk y) ≤ edist x y := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ^n)) (mk x) (mk y),
    IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ^n)) x y]
  exact isLocalRiemannianIsometry_mk.riemannianEDist_le x y

/-- *The projection $`\pi : \mathbb{R}^n \to \mathbb{R}^n / \mathbb{Z}^n` does not increase
distances.* -/
theorem dist_mk_mk_le (x y : ℝ^n) : dist (mk x) (mk y) ≤ dist x y := by
  have h := edist_mk_mk_le x y
  rwa [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h

/-- A $`C^1` curve of the flat torus on $`[0, 1]` starting at $`\pi x` lifts to a $`C^1` curve of
$`\mathbb{R}^n` starting at {lean}`x`, whose displacement is at most the length of the curve. -/
private theorem exists_mk_eq_edist_le_pathELength {γ : ℝ → FlatTorus n} {x : ℝ^n}
    (h0 : γ 0 = mk x) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ^n) 1 γ (Icc 0 1)) :
    ∃ z : ℝ^n, mk z = γ 1 ∧ edist x z ≤ pathELength 𝓘(ℝ, ℝ^n) γ 0 1 := by
  have h0s : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1s : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨Γ, hΓc, hΓ0, hΓγ⟩ := isCoveringMap_mk.exists_continuousOn_lift_of_convex
    (convex_Icc 0 1) hγ.continuousOn h0s h0.symm
  -- The lift is `C¹`, since the projection is a local diffeomorphism.
  have hΓ : ContDiffOn ℝ 1 Γ (Icc 0 1) := contMDiffOn_iff_contDiffOn.1
    ((isLocalDiffeomorph_mk.comp_contMDiffOn_iff hΓc).1 (hγ.congr hΓγ))
  refine ⟨Γ 1, hΓγ h1s, ?_⟩
  -- The projection preserves the norms of tangent vectors, so the length of `γ = π ∘ Γ` is at
  -- least the displacement of `Γ`.
  have hlen := TauCeti.Manifold.ofReal_mul_eNorm_sub_le_pathELength_comp (c := 1) zero_le_one hΓ
    (fun _ _ ↦ (contMDiff_mk _).mdifferentiableAt one_ne_zero)
    (fun _ _ v ↦ by rw [one_mul, norm_mfderiv_mk])
  rw [ENNReal.ofReal_one, one_mul, pathELength_congr hΓγ, hΓ0, ← eDist_eq_eNorm_sub,
    edist_comm] at hlen
  exact hlen

/-- *The distance of the flat torus is attained by lifts.* The distance from $`\pi x` to $`\pi y` is
the Euclidean distance from {lean}`x` to some point $`z` over $`\pi y`; by {name}`dist_mk_mk_le` it
is the least such distance. -/
theorem exists_mk_eq_and_dist_eq (x y : ℝ^n) :
    ∃ z : ℝ^n, mk z = mk y ∧ dist x z = dist (mk x) (mk y) := by
  have hS : IsClosed (mk ⁻¹' {mk y} : Set (ℝ^n)) := isClosed_singleton.preimage continuous_mk
  obtain ⟨z, hz, hxz⟩ := hS.exists_infDist_eq_dist ⟨y, rfl⟩ x
  refine ⟨z, hz, le_antisymm ?_ ?_⟩
  · -- Every curve from `π x` to `π y` lifts to a curve from `x` to a point over `π y`.
    rw [← hxz, ← ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← edist_dist,
      IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ^n))]
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
    obtain ⟨w, hw, hxw⟩ := exists_mk_eq_edist_le_pathELength h0 hγ
    refine le_trans ?_ hxw
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (infDist_le_dist_of_mem (hw.trans h1))
  · rw [← (mem_singleton_iff.1 hz)]
    exact dist_mk_mk_le x z

/-- Two points of $`\mathbb{R}^n` at distance less than $`1` with the same image in the flat torus
are equal, since every nonzero vector of $`\mathbb{Z}^n` has norm at least $`1`. -/
theorem eq_of_mk_eq_of_dist_lt_one {x y : ℝ^n} (h : mk x = mk y) (hxy : dist x y < 1) :
    x = y := by
  by_contra hne
  rw [dist_eq_norm] at hxy
  exact hxy.not_ge (one_le_norm_of_mem_lattice (mk_eq_mk_iff.1 h) (sub_ne_zero.2 hne))

/-- *The projection preserves distances at most $`1 / 2`.* -/
theorem dist_mk_mk_of_dist_le {x y : ℝ^n} (h : dist x y ≤ 1 / 2) :
    dist (mk x) (mk y) = dist x y := by
  refine le_antisymm (dist_mk_mk_le x y) ?_
  obtain ⟨z, hz, hxz⟩ := exists_mk_eq_and_dist_eq x y
  rw [← hxz]
  by_cases hzy : z = y
  · rw [hzy]
  -- Another point over `π y` is at distance at least `1` from `y`, so at least `1 / 2` from `x`.
  have hyz : 1 ≤ dist z y := by
    rw [dist_eq_norm]
    exact one_le_norm_of_mem_lattice (mk_eq_mk_iff.1 hz) (sub_ne_zero.2 hzy)
  linarith [dist_triangle_left z y x]

end TauCeti.FlatTorus
