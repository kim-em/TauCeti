/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Harmonic
import TauCeti.Analysis.InnerProductSpace.NormPow
import scripts.DocRoles

set_option doc.verso true

/-!
# Indicial roots of the Euclidean Laplacian

Let $`E` be a real inner product space of dimension $`n = m + 1`, with unit sphere $`S^m`.
Separating variables in polar coordinates, a function $`y \mapsto g(\|y\|) \, f(y / \|y\|)` whose
angular factor is an eigenfunction of the round Laplace–Beltrami operator,
$`\Delta_{S^m} f = -\mu f`, has Laplacian

$`\Delta (g(r) f) = (g'' + m g' / r - \mu g / r^2) f`

away from the origin ({name}`TauCeti.laplacian_comp_norm_mul_sphereExtend` with the eigen-equation
substituted): on each eigenspace of the sphere the Euclidean Laplacian is an ordinary differential
operator in the radius. On the power $`g(r) = r^{\delta}` this operator acts by multiplication by
its _indicial factor_,

$`\Delta (r^{\delta} f) = (\delta (\delta + m - 1) - \mu) r^{\delta - 2} f`

({forward}`TauCeti.laplacian_norm_rpow_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul`), so for a
nonzero eigenfunction $`r^{\delta} f` is harmonic on the punctured space exactly when
$`\delta (\delta + m - 1) = \mu` ({forward}`TauCeti.harmonicOnNhd_norm_rpow_mul_sphereExtend_iff`).

For the degree-$`j` spherical harmonics $`Y_j`, the restrictions of harmonic homogeneous polynomials
of degree $`j`, the eigenvalue is $`\mu = j (j + m - 1) = j (j + n - 2)` and the indicial factor
splits:

$`\Delta (r^{\delta} Y_j) = (\delta - j) (\delta + j + n - 2) r^{\delta - 2} Y_j`

({forward}`TauCeti.laplacian_norm_rpow_mul_sphereExtend_harmonicSphereRestriction`). The positive
Laplacian $`\Delta^+ = -\Delta` therefore acts on $`r^{\delta} Y_j` by
$`j (j + n - 2) - \delta (\delta + n - 2)`, and a nonzero $`r^{\delta} Y_j` is harmonic away from
the origin exactly for the two _indicial roots_ $`\delta = j` and $`\delta = 2 - n - j`
({forward}`TauCeti.harmonicOnNhd_norm_rpow_mul_sphereExtend_harmonicSphereRestriction_iff`). For
$`n = 3` and $`j = 0` these are the harmonic functions $`1` and $`r^{-1}`; for $`j = 1` they are the
coordinate functions $`x_i` and the dipoles $`x_i / r^3`.

The union of the indicial roots over all degrees is the set of _exceptional weights_
$`\{j : j \ge 0\} \cup \{2 - n - j : j \ge 0\}` of the Laplacian
({forward}`TauCeti.laplacianExceptionalWeights`). For $`n \ge 2` it is exactly the set of exponents
$`\delta` for which some nonzero $`r^{\delta} Y_j` is harmonic on the punctured space
({forward}`TauCeti.mem_laplacianExceptionalWeights_iff_exists_harmonicOnNhd`), because every degree
has a nonzero spherical harmonic there. The exceptional weights avoid the interval
$`2 - n < \delta < 0` ({forward}`TauCeti.disjoint_laplacianExceptionalWeights_Ioo`): for $`n \ge 3`
the two roots of each degree are distinct, the nonnegative roots lying above the interval and the
others below it. On weighted Sobolev spaces of the exterior of a ball the Laplacian is Fredholm for
weights away from the exceptional ones (Lee–Parker, Theorem 9.2), and the interval between the two
families is the range of weights in which harmonic functions decaying at infinity are studied.

## Main results

* {forward}`TauCeti.laplacian_norm_rpow_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul`: the
  indicial factor $`\delta (\delta + m - 1) - \mu`.
* {forward}`TauCeti.harmonicOnNhd_norm_rpow_mul_sphereExtend_iff`: $`r^{\delta} f` is harmonic away
  from $`0` iff $`\delta (\delta + m - 1) = \mu`.
* {forward}`TauCeti.laplacian_norm_rpow_mul_sphereExtend_harmonicSphereRestriction`,
  {forward}`TauCeti.harmonicOnNhd_norm_rpow_mul_sphereExtend_harmonicSphereRestriction_iff`: the
  factored indicial factor $`(\delta - j) (\delta + j + m - 1)` of a spherical harmonic and its two
  roots.
* {forward}`TauCeti.laplacianExceptionalWeights`: the exceptional weights
  $`\{j\} \cup \{2 - n - j\}`.
* {forward}`TauCeti.mem_laplacianExceptionalWeights_iff_exists_harmonicOnNhd`: they are the
  exponents of nonzero harmonic functions $`r^{\delta} Y_j` on the punctured space.
* {forward}`TauCeti.disjoint_laplacianExceptionalWeights_Ioo`: no exceptional weight lies in
  $`(2 - n, 0)`.

## References

* S. Axler, P. Bourdon and W. Ramey, _Harmonic Function Theory_, 2nd ed., Springer GTM 137
  (2001), Chapter 5 (spherical harmonics and the harmonic functions $`r^j Y_j` and
  $`r^{2 - n - j} Y_j`).
* J. M. Lee and T. H. Parker, _The Yamabe problem_, Bull. Amer. Math. Soc. 17 (1987), 37–91,
  §9 (the exceptional values of the Laplacian on weighted spaces).
* R. Bartnik, _The mass of an asymptotically flat manifold_, Comm. Pure Appl. Math. 39 (1986),
  661–693, §1 (exceptional values $`\{j\} \cup \{2 - n - j\}` of the Euclidean Laplacian).
-/

public section

open Laplacian Metric Module Set InnerProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

/-! ### Eigenfunctions of the round sphere -/

section Eigenfunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
  [Fact (finrank ℝ E = m + 1)] [FiniteDimensional ℝ E]

/-- *The indicial factor of an eigenfunction.* If the angular factor {lean}`f` satisfies
$`\Delta_{S^m} f = -\mu f` in the direction of $`x \ne 0`, then
$`\Delta (r^{\delta} f) = (\delta (\delta + m - 1) - \mu) r^{\delta - 2} f` at {lean}`x`. -/
theorem laplacian_norm_rpow_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul (δ : ℝ)
    {f : sphere (0 : E) 1 → ℝ} {μ : ℝ} {x : E} (hx : x ≠ 0)
    (hf : ContMDiffAt (𝓡 m) 𝓘(ℝ) 2 f
      ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx)⟩)
    (heig : Manifold.laplaceBeltrami (𝓡 m) f
        ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx)⟩ =
      -μ * f ⟨NormedSpace.normalize x,
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx)⟩) :
    Δ (fun y : E ↦ ‖y‖ ^ δ * sphereExtend f y) x =
      (δ * (δ + m - 1) - μ) * ‖x‖ ^ (δ - 2) * sphereExtend f x := by
  rw [laplacian_norm_rpow_mul_sphereExtend δ hx hf, heig, sphereExtend_of_ne_zero f hx]
  ring

/-- *Indicial roots of an eigenfunction.* For a nonzero $`C^2` eigenfunction {lean}`f` of the round
sphere, $`\Delta_{S^m} f = -\mu f`, the function $`y \mapsto \|y\|^{\delta} \, f(y / \|y\|)` is
harmonic on the punctured space exactly when {lean}`δ` is a root of the indicial equation
$`\delta (\delta + m - 1) = \mu`. -/
theorem harmonicOnNhd_norm_rpow_mul_sphereExtend_iff {f : sphere (0 : E) 1 → ℝ} {μ : ℝ}
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ) 2 f)
    (heig : ∀ p, Manifold.laplaceBeltrami (𝓡 m) f p = -μ * f p) (hf0 : f ≠ 0) (δ : ℝ) :
    HarmonicOnNhd (fun y : E ↦ ‖y‖ ^ δ * sphereExtend f y) {0}ᶜ ↔ δ * (δ + m - 1) = μ := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hf0
    have hp0 : (p : E) ≠ 0 := ne_zero_of_mem_unit_sphere p
    have hΔ := (h p hp0).2.self_of_nhds
    rw [laplacian_norm_rpow_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul δ hp0 (hf _)
      (heig _)] at hΔ
    rw [norm_eq_of_mem_sphere p, Real.one_rpow, mul_one, sphereExtend_coe, Pi.zero_apply] at hΔ
    exact sub_eq_zero.1 ((mul_eq_zero.1 hΔ).resolve_right hp)
  · intro hδ x hx
    refine ⟨(contDiffAt_norm_rpow_of_ne δ hx).mul (contDiffAt_sphereExtend hx (hf _)), ?_⟩
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    rw [laplacian_norm_rpow_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul δ hy (hf _) (heig _),
      hδ, sub_self, zero_mul, zero_mul, Pi.zero_apply]

end Eigenfunction

/-! ### Spherical harmonics -/

section SphericalHarmonic

variable {σ : Type*} [Fintype σ] {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ σ) = m + 1)]

/-- *The indicial factor of a spherical harmonic.* For a harmonic homogeneous polynomial {lean}`p`
of degree {lean}`j` in $`n = m + 1` variables, with restriction $`Y_j` to the unit sphere,
$`\Delta (r^{\delta} Y_j) = (\delta - j) (\delta + j + m - 1) r^{\delta - 2} Y_j` away from the
origin. -/
theorem laplacian_norm_rpow_mul_sphereExtend_harmonicSphereRestriction (δ : ℝ) {j : ℕ}
    (p : MvPolynomial.harmonicSubmodule σ ℝ j) {x : EuclideanSpace ℝ σ} (hx : x ≠ 0) :
    Δ (fun y ↦ ‖y‖ ^ δ * sphereExtend (MvPolynomial.harmonicSphereRestriction σ j p) y) x =
      (δ - j) * (δ + j + m - 1) * ‖x‖ ^ (δ - 2) *
        sphereExtend (MvPolynomial.harmonicSphereRestriction σ j p) x := by
  rw [laplacian_norm_rpow_mul_sphereExtend_of_laplaceBeltrami_eq_neg_mul (m := m) δ hx
    (contMDiff_harmonicSphereRestriction j p _) (μ := j * (j + m - 1))
    (by rw [laplaceBeltrami_harmonicSphereRestriction]; ring)]
  ring

/-- *The two indicial roots of a spherical harmonic.* For a nonzero harmonic homogeneous polynomial
{lean}`p` of degree {lean}`j` in $`n = m + 1` variables, with restriction $`Y_j` to the unit sphere,
$`r^{\delta} Y_j` is harmonic on the punctured space exactly when $`\delta = j` or
$`\delta = 2 - n - j`, written here as $`1 - m - j`. -/
theorem harmonicOnNhd_norm_rpow_mul_sphereExtend_harmonicSphereRestriction_iff {j : ℕ}
    {p : MvPolynomial.harmonicSubmodule σ ℝ j} (hp : p ≠ 0) (δ : ℝ) :
    HarmonicOnNhd
        (fun y ↦ ‖y‖ ^ δ * sphereExtend (MvPolynomial.harmonicSphereRestriction σ j p) y) {0}ᶜ ↔
      δ = j ∨ δ = 1 - m - j := by
  have : Nonempty σ := by
    rw [← Fintype.card_pos_iff, ← finrank_euclideanSpace (𝕜 := ℝ),
      (Fact.out : finrank ℝ (EuclideanSpace ℝ σ) = m + 1)]
    exact m.succ_pos
  have hY : ⇑(MvPolynomial.harmonicSphereRestriction σ j p) ≠ 0 := fun h ↦
    hp <| MvPolynomial.harmonicSphereRestriction_injective j <| by
      rw [map_zero]
      exact ContinuousMap.coe_injective h
  rw [harmonicOnNhd_norm_rpow_mul_sphereExtend_iff (m := m)
    (contMDiff_harmonicSphereRestriction j p)
    (μ := j * (j + m - 1))
    (fun x ↦ by rw [laplaceBeltrami_harmonicSphereRestriction]; ring) hY]
  constructor
  · intro h
    have h' : (δ - j) * (δ - (1 - m - j)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h' | h'
    · exact Or.inl (sub_eq_zero.1 h')
    · exact Or.inr (sub_eq_zero.1 h')
  · rintro (rfl | rfl) <;> ring

end SphericalHarmonic

/-! ### The exceptional weights -/

/-- The *exceptional weights* of the Laplacian on $`\mathbb{R}^n`: the indicial roots $`j` and
$`2 - n - j` of all degrees $`j \ge 0`. These are the exponents $`\delta` for which some nonzero
$`r^{\delta} Y_j` with $`Y_j` a spherical harmonic is harmonic away from the origin
({forward}`TauCeti.mem_laplacianExceptionalWeights_iff_exists_harmonicOnNhd`, for $`n \ge 2`). -/
def laplacianExceptionalWeights (n : ℕ) : Set ℝ :=
  {δ | ∃ j : ℕ, δ = j ∨ δ = 2 - n - j}

@[simp]
theorem mem_laplacianExceptionalWeights_iff {n : ℕ} {δ : ℝ} :
    δ ∈ laplacianExceptionalWeights n ↔ ∃ j : ℕ, δ = j ∨ δ = 2 - n - j :=
  Iff.rfl

/-- A weight is exceptional exactly when the indicial factor $`(\delta - j) (\delta + j + n - 2)` of
some degree $`j` vanishes. -/
theorem mem_laplacianExceptionalWeights_iff_exists_mul_eq_zero {n : ℕ} {δ : ℝ} :
    δ ∈ laplacianExceptionalWeights n ↔ ∃ j : ℕ, (δ - j) * (δ + j + n - 2) = 0 := by
  simp only [mem_laplacianExceptionalWeights_iff, mul_eq_zero, sub_eq_zero]
  refine exists_congr fun j ↦ or_congr Iff.rfl ⟨fun h ↦ by rw [h]; ring, fun h ↦ ?_⟩
  linear_combination h

/-- Every nonnegative integer is an exceptional weight. -/
theorem natCast_mem_laplacianExceptionalWeights (n j : ℕ) :
    (j : ℝ) ∈ laplacianExceptionalWeights n :=
  ⟨j, Or.inl rfl⟩

/-- The negative indicial root $`2 - n - j` of each degree is an exceptional weight. -/
theorem two_sub_sub_mem_laplacianExceptionalWeights (n j : ℕ) :
    (2 - n - j : ℝ) ∈ laplacianExceptionalWeights n :=
  ⟨j, Or.inr rfl⟩

/-- *The exceptional weights are the indicial roots of spherical harmonics.* On
{lean}`EuclideanSpace ℝ σ` of dimension $`n = m + 1 \ge 2`, a weight {lean}`δ` is exceptional
exactly when $`r^{\delta} Y_j` is harmonic on the punctured space for some nonzero spherical
harmonic $`Y_j`. In dimension one the statement fails: $`2` is exceptional, but there is no nonzero
harmonic polynomial of degree $`2` in one variable. -/
theorem mem_laplacianExceptionalWeights_iff_exists_harmonicOnNhd {σ : Type*} [Fintype σ] {m : ℕ}
    [Fact (finrank ℝ (EuclideanSpace ℝ σ) = m + 1)] (hm : 1 ≤ m) (δ : ℝ) :
    δ ∈ laplacianExceptionalWeights (m + 1) ↔
      ∃ j : ℕ, ∃ p : MvPolynomial.harmonicSubmodule σ ℝ j, p ≠ 0 ∧
        HarmonicOnNhd
          (fun y ↦ ‖y‖ ^ δ * sphereExtend (MvPolynomial.harmonicSphereRestriction σ j p) y)
          {0}ᶜ := by
  have hroot (j : ℕ) : (2 - ((m + 1 : ℕ) : ℝ) - j) = 1 - m - j := by push_cast; ring
  constructor
  · rintro ⟨j, hj⟩
    have hσ : Fintype.card σ = m + 1 := by
      rw [← finrank_euclideanSpace (𝕜 := ℝ)]
      exact Fact.out
    have : Nontrivial (MvPolynomial.harmonicSubmodule σ ℝ j) :=
      Module.nontrivial_of_finrank_pos (R := ℝ)
        (MvPolynomial.finrank_harmonicSubmodule_pos (by omega) j)
    obtain ⟨p, hp⟩ := exists_ne (0 : MvPolynomial.harmonicSubmodule σ ℝ j)
    refine ⟨j, p, hp, ?_⟩
    rw [harmonicOnNhd_norm_rpow_mul_sphereExtend_harmonicSphereRestriction_iff (m := m) hp,
      ← hroot]
    exact hj
  · rintro ⟨j, p, hp, h⟩
    rw [harmonicOnNhd_norm_rpow_mul_sphereExtend_harmonicSphereRestriction_iff (m := m) hp,
      ← hroot] at h
    exact ⟨j, h⟩

/-- *The gap between the two families of exceptional weights.* No exceptional weight of the
Laplacian on $`\mathbb{R}^n` lies strictly between $`2 - n` and $`0`: the roots $`j` are nonnegative
and the roots $`2 - n - j` are at most $`2 - n`. For $`n \ge 3` the interval is nonempty; there the
root $`2 - n - j` is negative while $`j \ge 0`, so the two indicial roots of each degree are
distinct. -/
theorem disjoint_laplacianExceptionalWeights_Ioo (n : ℕ) :
    Disjoint (laplacianExceptionalWeights n) (Ioo (2 - n : ℝ) 0) := by
  refine Set.disjoint_left.2 ?_
  rintro δ ⟨j, rfl | rfl⟩ ⟨h₁, h₂⟩
  · exact (Nat.cast_nonneg j).not_gt h₂
  · have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith

end TauCeti
