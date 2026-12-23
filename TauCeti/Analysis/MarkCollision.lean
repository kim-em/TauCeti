/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Comp
public import TauCeti.Topology.Compactification.OnePoint.Nhds
public import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.MetricSpace.ProperSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Colliding marked points, ghost components and marks on bubbles

In Gromov compactness for maps with marked points, two or more marked points of the domain may
converge to the same point $`z_0`. If the maps themselves converge near $`z_0`, nothing bubbles off
there, but the marked points must still be kept apart in the limit: they move onto a new
component of the domain, attached at $`z_0`, on which the limit map is constant. This *ghost
component* is found by rescaling at the colliding marks, and this file proves the two facts that
describe it.

* *The rescaled maps converge to a constant.* Let $`u(i)` converge locally uniformly near $`z_0` to
  a map $`v` continuous at $`z_0`, and rescale at centres $`c i \to z_0` by scales
  $`\varepsilon i \to 0` to the maps $`w \mapsto u(i)(c(i) + \varepsilon(i) \cdot w)`. These
  converge to the constant map at $`v z_0`, uniformly on bounded sets
  ({name}`TendstoLocallyUniformlyOn.tendstoUniformlyOn_comp_add_smul`), hence locally uniformly on
  the whole domain ({name}`TendstoLocallyUniformlyOn.tendstoLocallyUniformly_comp_add_smul`); these
  general facts live in {module}`TauCeti.Topology.UniformSpace.LocallyUniformConvergence`. The
  target is any uniform space, such as a manifold read through an embedding into a normed space. If
  the derivatives of $`u(i)` are bounded near $`z_0`, the derivatives of the rescaled maps are
  $`\varepsilon i` times them and converge uniformly on bounded sets to $`0`
  ({forward}`TauCeti.tendstoUniformlyOn_fderiv_comp_add_smul_zero`).
* *Rescaling by the spread of the marks separates them.* Let finitely many marks $`z(k, n)` converge
  to $`z_0`, two of them, $`z k_0 n` and $`z k_1 n`, distinct for every $`n`. Rescale at the centre
  $`z k_0 n` by the spread $`\varepsilon n = \max_k \|z k n - z k_0 n\| > 0`, which tends to $`0`.
  The rescaled marks $`(\varepsilon n)^{-1} \cdot (z k n - z k_0 n)` lie in the closed unit ball,
  and, in a proper (for instance finite dimensional) domain, along a subsequence they converge to
  points $`\zeta k` with $`\zeta k_0 = 0` and $`\|\zeta k\| = 1` for some $`k`
  ({forward}`TauCeti.exists_strictMono_tendsto_smul_sub`). So the limit marks occupy at least two
  distinct points of the ghost component, which with its node at infinity has at least three special
  points and is stable. Marks with equal limits $`\zeta k` collide again on the ghost component, and
  the construction repeats there, giving a tree of ghost components.

Both together give one level of the ghost tree at a collision point
({forward}`TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_smul`). This
is the counterpart, for marked points, of rescaling at a point where the derivatives blow up
({name (scope := "TauCeti.Analysis.Hofer")}`TauCeti.exists_tendsto_norm_fderiv_rescale_le`), which
produces a nonconstant bubble instead.

*Marks at a bubbling point.* Where the derivatives blow up, the marks converging there are
distributed over the bubble tree. A level of the tree is given by rescaling the maps at centres
$`c(n)` by scales $`\varepsilon n`, the maps $`w \mapsto u(n)(c(n) + \varepsilon(n) \cdot w)`
converging locally uniformly off the finitely many bubbling points of the level; each mark
$`z(k, n)` is read in the coordinate of the level, $`(\varepsilon n)^{-1} \cdot (z k n - c n)`.

* Along a subsequence every rescaled mark converges in the one-point compactification of the domain,
  the Riemann sphere of the level when the domain is the plane
  ({forward}`TendstoLocallyUniformlyOn.exists_strictMono_tendsto_coe_inv_smul_sub`). A mark whose
  limit $`w` is not a bubbling point lies on the level there: its images converge to the value of
  the limit map at $`w` ({forward}`TendstoLocallyUniformlyOn.tendsto_comp_of_tendsto_inv_smul_sub`).
  A mark whose limit is the point at infinity escapes every bounded set of the level
  ({name}`TauCeti.tendsto_coe_infty_iff_tendsto_cobounded`) and leaves it towards the level below.
  Marks whose limit is a bubbling point are not treated here.
* Marks with the same limit on the level, away from its bubbling points, collide there, and are
  separated by a constant ghost component attached to the level at that point, found by rescaling
  the level once more at the marks
  ({forward}`TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_mul_smul`).
  The ghost is a rescaling of the original maps at a mark by the product of the two scales.

*Marks in a neck.* The marks that leave a level through infinity but still converge to the bubbling
point below lie in the neck between the two levels, the annuli
$`K \varepsilon_n \le \|w - s_n\| \le r` around the centres $`s_n` of the level, of scales
$`\varepsilon_n`. Where the neck estimates hold, that is, for every $`\eta > 0` some such neck is
eventually mapped into the $`\eta`-neighbourhood of the node $`p`, the neck is placed as follows.

* The maps converge to $`p` uniformly on annuli $`a_n \le \|w - s_n\| \le b_n` with
  $`a_n / \varepsilon_n \to \infty` and $`b_n \to 0`
  ({forward}`TauCeti.eventually_forall_dist_lt_of_neck`). So a mark in the neck has images
  converging to $`p` ({forward}`TauCeti.tendsto_comp_of_neck`).
* Read at any intermediate scale $`\tau_n`, with $`\tau_n / \varepsilon_n \to \infty` and
  $`\tau_n \to 0`, the maps converge to the constant map at $`p`, locally uniformly off $`0`
  ({forward}`TauCeti.tendstoLocallyUniformlyOn_comp_add_smul_of_neck`): a constant ghost component
  with nodes at $`0`, towards the level, and at infinity, towards the level below.
* Finitely many marks in the neck, rescaled at the centres by their spread, converge along a
  subsequence to points of the closed unit ball, at least one on the unit sphere, and the spread is
  then such an intermediate scale
  ({forward}`TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_comp_add_smul_of_neck`). So the
  marks sit on a stable ghost component in the neck. Marks whose limit is $`0` lie deeper in the
  neck, where the construction repeats.

## Main results

* {forward}`TauCeti.tendstoUniformlyOn_fderiv_comp_add_smul_zero`: under a derivative bound, the
  derivatives of the rescaled maps converge uniformly on bounded sets to $`0`.
* {forward}`TauCeti.exists_strictMono_tendsto_smul_sub`: marks rescaled by their spread converge,
  along a subsequence, to at least two distinct points.
* {forward}`TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_smul`: the
  ghost component at a collision of marks.
* {forward}`TendstoLocallyUniformlyOn.tendsto_comp_of_tendsto_inv_smul_sub`: a mark converging to a
  point of a level that is not a bubbling point has images converging to the value of the level
  there.
* {forward}`TendstoLocallyUniformlyOn.exists_strictMono_tendsto_coe_inv_smul_sub`: the marks at a
  level of the bubble tree converge, along a subsequence, in the one-point compactification of its
  domain.
* {forward}`TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_mul_smul`:
  the ghost component at marks colliding on a level of the bubble tree.
* {forward}`TauCeti.tendsto_comp_of_neck`: a mark in a neck has images converging to the node.
* {forward}`TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_comp_add_smul_of_neck`: the ghost
  component carrying the marks in a neck.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 5.3 (Gromov convergence of stable maps with marked
  points) and the proof of Theorem 5.3.1, where colliding marked points create ghost bubbles.
-/

public section

open Bornology Filter Function Metric Set Topology Uniformity

variable {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι} {c : ι → E} {z₀ : E} {B : Set E}

namespace TauCeti

section Field

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {ε : ι → 𝕜}

/-- *The derivatives of maps rescaled at a point tend to zero.* Let the derivatives of $`u(i)` be
bounded by {lean}`M` on a ball about {lean}`z₀`, eventually. For centres $`c i \to z_0` and scales
$`\varepsilon i \to 0`, the derivatives of the rescaled maps
$`w \mapsto u(i)(c(i) + \varepsilon(i) \cdot w)`, which are $`\varepsilon i` times those of $`u(i)`,
converge to $`0`, uniformly on every bounded set. -/
theorem tendstoUniformlyOn_fderiv_comp_add_smul_zero {u : ι → E → F} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ᶠ i in l, ∀ z ∈ ball z₀ r, ‖fderiv 𝕜 (u i) z‖ ≤ M) (hc : Tendsto c l (𝓝 z₀))
    (hε : Tendsto ε l (𝓝 0)) (hB : IsBounded B) :
    TendstoUniformlyOn (fun i w ↦ fderiv 𝕜 (fun w' ↦ u i (c i + ε i • w')) w) 0 l B := by
  -- The rescaled points eventually lie in the ball where the derivatives are bounded.
  have hin : ∀ᶠ i in l, ∀ w ∈ B, c i + ε i • w ∈ ball z₀ r :=
    eventually_prod_principal_iff.1
      (hc.add_smul_prod_principal hε hB (ball_mem_nhds z₀ hr))
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hsmall : ∀ᶠ i in l, ‖ε i‖ * max M 0 < δ := by
    have h := hε.norm.mul_const (max M 0)
    rw [norm_zero, zero_mul] at h
    exact h.eventually (gt_mem_nhds hδ)
  filter_upwards [hM, hin, hsmall] with i hM hin hsmall w hw
  rw [Pi.zero_apply, dist_zero_left, fderiv_comp_add_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left ((hM _ (hin w hw)).trans (le_max_left M 0))
    (norm_nonneg _)).trans_lt hsmall

end Field

variable [NormedSpace ℝ E]

/-- *Colliding marks rescaled by their spread.* Let finitely many sequences of points $`z(k, n)` of
a proper (for instance finite dimensional) space converge to the same point {lean}`z₀`, with
$`z k_1 n \ne z k_0 n` for every $`n`. Let $`\varepsilon n > 0` be their spread
$`\max_k \|z k n - z k_0 n\|`, which tends to $`0`. Then along a subsequence the rescaled points
$`(\varepsilon n)^{-1} \cdot (z k n - z k_0 n)` converge to points $`\zeta k` of the closed unit
ball with $`\zeta k_0 = 0` and $`\|\zeta k\| = 1` for some $`k`. So the rescaled points do not all
come together in the limit. -/
theorem exists_strictMono_tendsto_smul_sub [ProperSpace E] {κ : Type*} [Finite κ]
    {z : κ → ℕ → E} {k₀ k₁ : κ} (hz : ∀ k, Tendsto (z k) atTop (𝓝 z₀))
    (hne : ∀ n, z k₁ n ≠ z k₀ n) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ζ : κ → E, ζ k₀ = 0 ∧ (∀ k, ‖ζ k‖ ≤ 1) ∧
        (∃ k, ‖ζ k‖ = 1) ∧
        ∀ k, Tendsto (fun n ↦ (ε (φ n))⁻¹ • (z k (φ n) - z k₀ (φ n))) atTop (𝓝 (ζ k)) := by
  cases nonempty_fintype κ
  have : Nonempty κ := ⟨k₀⟩
  set ε : ℕ → ℝ := fun n ↦ ⨆ k, ‖z k n - z k₀ n‖
  have hle (n : ℕ) (k : κ) : ‖z k n - z k₀ n‖ ≤ ε n :=
    le_ciSup (f := fun k ↦ ‖z k n - z k₀ n‖) (Set.finite_range _).bddAbove k
  have hpos (n : ℕ) : 0 < ε n := (norm_pos_iff.2 (sub_ne_zero.2 (hne n))).trans_le (hle n k₁)
  -- The spread is squeezed between `0` and the sum of the distances, which tends to `0`.
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ∑ k, ‖z k n - z k₀ n‖) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun k _ ↦ ((hz k).sub (hz k₀)).norm
    refine squeeze_zero (fun n ↦ (hpos n).le) (fun n ↦ ?_) hsum
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ ‖z k n - z k₀ n‖)
    rw [show ε n = ‖z k n - z k₀ n‖ from hk.symm]
    exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (z k n - z k₀ n)) (Finset.mem_univ k)
  -- The rescaled points lie in the closed unit ball, and one of them on the unit sphere.
  set y : ℕ → κ → E := fun n k ↦ (ε n)⁻¹ • (z k n - z k₀ n)
  have hnorm (n : ℕ) (k : κ) : ‖y n k‖ = ‖z k n - z k₀ n‖ / ε n := by
    simp [y, norm_smul, abs_of_pos (hpos n), div_eq_inv_mul]
  have hy (n : ℕ) : y n ∈ Set.pi univ fun _ ↦ closedBall (0 : E) 1 := fun k _ ↦ by
    rw [mem_closedBall_zero_iff, hnorm, div_le_one (hpos n)]
    exact hle n k
  obtain ⟨ζ, hζ, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).tendsto_subseq hy
  have hlim' (k : κ) : Tendsto (fun n ↦ y (φ n) k) atTop (𝓝 (ζ k)) := tendsto_pi_nhds.1 hlim k
  refine ⟨ε, hpos, hε, φ, hφ, ζ, ?_, fun k ↦ mem_closedBall_zero_iff.1 (hζ k trivial), ?_, hlim'⟩
  · exact tendsto_nhds_unique (hlim' k₀) (by simp [y])
  -- Some mark attains the spread for infinitely many `n`, and its limit lies on the unit sphere.
  have hfreq : ∃ᶠ n in atTop, ∃ k, ‖y (φ n) k‖ = 1 := Eventually.frequently <|
    Eventually.of_forall fun n ↦ by
      obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ ‖z k (φ n) - z k₀ (φ n)‖)
      exact ⟨k, by rw [hnorm, hk, div_self (hpos _).ne']⟩
  obtain ⟨k, hk⟩ := frequently_exists.1 hfreq
  exact ⟨k, mem_sphere_zero_iff_norm.1 (isClosed_sphere.mem_of_frequently_of_tendsto
    (hk.mono fun n hn ↦ mem_sphere_zero_iff_norm.2 hn) (hlim' k))⟩

end TauCeti

namespace TendstoLocallyUniformlyOn

variable {X : Type*} [UniformSpace X] [NormedSpace ℝ E] {v : E → X} {U : Set E}

/-- *The ghost component at colliding marks.* Let $`u(n)` converge locally uniformly on a
neighbourhood {lean}`U` of {lean}`z₀` to a map {lean}`v` continuous at {lean}`z₀`, and let finitely
many marks $`z(k, n)` of a proper (for instance finite dimensional) domain converge to {lean}`z₀`,
with $`z k_1 n \ne z k_0 n` for every $`n`. Then there are scales $`\varepsilon n > 0` tending to
$`0` and a subsequence along which

* the marks rescaled at $`z k_0 n` by $`\varepsilon n` converge to points $`\zeta k` of the closed
  unit ball, with $`\zeta k_0 = 0` and $`\|\zeta k\| = 1` for some $`k`, so at least two distinct
  points;
* the maps rescaled in the same way, $`w \mapsto u(n)(z(k_0, n) + \varepsilon(n) \cdot w)`, converge
  locally uniformly to the constant map at {lean}`v z₀`.

So the limit is a constant ghost component carrying the marks at at least two distinct points. -/
theorem exists_strictMono_tendstoLocallyUniformly_comp_add_smul [ProperSpace E]
    {u : ℕ → E → X} {κ : Type*} [Finite κ] {z : κ → ℕ → E} {k₀ k₁ : κ}
    (hu : TendstoLocallyUniformlyOn u v atTop U) (hU : U ∈ 𝓝 z₀) (hv : ContinuousAt v z₀)
    (hz : ∀ k, Tendsto (z k) atTop (𝓝 z₀)) (hne : ∀ n, z k₁ n ≠ z k₀ n) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ζ : κ → E, ζ k₀ = 0 ∧ (∀ k, ‖ζ k‖ ≤ 1) ∧
        (∃ k, ‖ζ k‖ = 1) ∧
        (∀ k, Tendsto (fun n ↦ (ε (φ n))⁻¹ • (z k (φ n) - z k₀ (φ n))) atTop (𝓝 (ζ k))) ∧
        TendstoLocallyUniformly (fun n w ↦ u (φ n) (z k₀ (φ n) + ε (φ n) • w))
          (fun _ ↦ v z₀) atTop := by
  obtain ⟨ε, hpos, hε, φ, hφ, ζ, hζ₀, hζ, hζ₁, hlim⟩ :=
    TauCeti.exists_strictMono_tendsto_smul_sub hz hne
  refine ⟨ε, hpos, hε, φ, hφ, ζ, hζ₀, hζ, hζ₁, hlim, ?_⟩
  -- Along the subsequence the maps still converge locally uniformly.
  exact (hu.comp_tendsto hφ.tendsto_atTop).tendstoLocallyUniformly_comp_add_smul hU hv
    ((hz k₀).comp hφ.tendsto_atTop) (hε.comp hφ.tendsto_atTop)

/-- *A mark on a bubble.* Let the maps $`u(n)` rescaled at centres $`c(n)` by nonzero scales
$`\varepsilon n`, $`w \mapsto u(n)(c(n) + \varepsilon(n) \cdot w)`, converge locally uniformly on a
neighbourhood {lean}`U` of {lean}`w₀` to a map {lean}`v` continuous at {lean}`w₀`, as near a point
of a level of the bubble tree that is not a bubbling point of that level. If marks $`z(n)`, read in
the rescaled coordinate $`(\varepsilon n)^{-1} \cdot (z n - c n)`, converge to {lean}`w₀`, then
their images $`u(n)(z(n))` converge to {lean}`v w₀`: the mark lies on the level at {lean}`w₀`. -/
theorem tendsto_comp_of_tendsto_inv_smul_sub {u : ι → E → X} {ε : ι → ℝ} {z : ι → E}
    {w₀ : E} (hu : TendstoLocallyUniformlyOn (fun n w ↦ u n (c n + ε n • w)) v l U)
    (hU : U ∈ 𝓝 w₀) (hv : ContinuousAt v w₀) (hε : ∀ᶠ n in l, ε n ≠ 0)
    (hz : Tendsto (fun n ↦ (ε n)⁻¹ • (z n - c n)) l (𝓝 w₀)) :
    Tendsto (fun n ↦ u n (z n)) l (𝓝 (v w₀)) := by
  refine (hu.tendsto_comp hv.continuousWithinAt (mem_of_mem_nhds hU)
    (by rwa [nhdsWithin_eq_nhds.2 hU])).congr' ?_
  filter_upwards [hε] with n hn
  rw [smul_inv_smul₀ hn, add_sub_cancel]

/-- *The marks at a level of the bubble tree.* Let the maps $`u(n)` rescaled at centres $`c(n)` by
nonzero scales $`\varepsilon n`, $`w \mapsto u(n)(c(n) + \varepsilon(n) \cdot w)`, converge locally
uniformly on an open set {lean}`U` of a proper (for instance finite dimensional) domain to a map
{lean}`v` continuous on {lean}`U`, as off the finite set of bubbling points of a level of the bubble
tree, and let finitely many marks $`z(k, n)` be given. Then along a subsequence every mark, read in
the rescaled coordinate $`(\varepsilon n)^{-1} \cdot (z k n - c n)`, converges to a point $`\zeta k`
of the one-point compactification of the domain, the Riemann sphere of the level when the domain is
the plane, and

* if $`\zeta k` is a point $`w` of {lean}`U`, the images $`u(n)(z(k, n))` converge to $`v(w)`, so
  the mark lies on the level at $`w`;
* if $`\zeta k = \infty`, the rescaled marks escape every bounded set
  ({name}`TauCeti.tendsto_coe_infty_iff_tendsto_cobounded`), so the mark leaves the level through
  its point at infinity, towards the level below.

The theorem gives no information about a limit $`\zeta k` that is a point outside {lean}`U`.

Marks with the same limit in {lean}`U` collide on the level, and are separated by a ghost component
there
({forward}`TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_mul_smul`).
-/
theorem exists_strictMono_tendsto_coe_inv_smul_sub [ProperSpace E] {u : ℕ → E → X}
    {c : ℕ → E} {ε : ℕ → ℝ} {κ : Type*} [Finite κ] (z : κ → ℕ → E)
    (hu : TendstoLocallyUniformlyOn (fun n w ↦ u n (c n + ε n • w)) v atTop U) (hU : IsOpen U)
    (hv : ContinuousOn v U) (hε : ∀ n, ε n ≠ 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ζ : κ → OnePoint E,
      (∀ k, Tendsto (fun n ↦ (((ε (φ n))⁻¹ • (z k (φ n) - c (φ n)) : E) : OnePoint E)) atTop
        (𝓝 (ζ k))) ∧
      ∀ k, ∀ w ∈ U, ζ k = w → Tendsto (fun n ↦ u (φ n) (z k (φ n))) atTop (𝓝 (v w)) := by
  -- The rescaled marks lie in the compact, first countable space `κ → OnePoint E`.
  obtain ⟨ζ, -, φ, hφ, hlim⟩ := (isCompact_univ (X := κ → OnePoint E)).tendsto_subseq
    (x := fun n k ↦ (((ε n)⁻¹ • (z k n - c n) : E) : OnePoint E)) fun _ ↦ mem_univ _
  have hlim' (k : κ) := tendsto_pi_nhds.1 hlim k
  refine ⟨φ, hφ, ζ, hlim', fun k w hw hζ ↦ ?_⟩
  have hk := hlim' k
  rw [hζ] at hk
  exact (hu.comp_tendsto hφ.tendsto_atTop).tendsto_comp_of_tendsto_inv_smul_sub
    (hU.mem_nhds hw) (hv.continuousAt (hU.mem_nhds hw)) (Eventually.of_forall fun n ↦ hε _)
    (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 hk)

/-- *The ghost component at marks colliding on a bubble.* Let the maps $`u(n)` rescaled at centres
$`c(n)` by nonzero scales $`\varepsilon n`, $`w \mapsto u(n)(c(n) + \varepsilon(n) \cdot w)`,
converge locally uniformly on a neighbourhood {lean}`U` of {lean}`w₀` to a map {lean}`v` continuous
at {lean}`w₀`, and let finitely many marks $`z(k, n)` of a proper (for instance finite dimensional)
domain, read in the rescaled coordinate $`(\varepsilon n)^{-1} \cdot (z k n - c n)`, all converge to
{lean}`w₀`, with $`z k_1 n \ne z k_0 n` for every $`n`. Then there are scales $`\delta n > 0`
tending to $`0` and a subsequence along which

* the marks rescaled at $`z k_0 n` by the composite scales $`\varepsilon(n) \cdot \delta(n)`
  converge to points $`\zeta k` of the closed unit ball, with $`\zeta k_0 = 0` and
  $`\|\zeta k\| = 1` for some $`k`, so at least two distinct points;
* the maps rescaled in the same way,
  $`w \mapsto u(n)(z(k_0, n) + (\varepsilon(n) \cdot \delta(n)) \cdot w)`, converge locally
  uniformly to the constant map at {lean}`v w₀`.

So the marks are separated on a constant ghost component attached to the level at {lean}`w₀`, whose
coordinate is that of the level rescaled again at the marks. -/
theorem exists_strictMono_tendstoLocallyUniformly_comp_add_mul_smul [ProperSpace E]
    {u : ℕ → E → X} {c : ℕ → E} {ε : ℕ → ℝ} {w₀ : E} {κ : Type*} [Finite κ] {z : κ → ℕ → E}
    {k₀ k₁ : κ} (hu : TendstoLocallyUniformlyOn (fun n w ↦ u n (c n + ε n • w)) v atTop U)
    (hU : U ∈ 𝓝 w₀) (hv : ContinuousAt v w₀) (hε : ∀ n, ε n ≠ 0)
    (hz : ∀ k, Tendsto (fun n ↦ (ε n)⁻¹ • (z k n - c n)) atTop (𝓝 w₀))
    (hne : ∀ n, z k₁ n ≠ z k₀ n) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ζ : κ → E, ζ k₀ = 0 ∧ (∀ k, ‖ζ k‖ ≤ 1) ∧
        (∃ k, ‖ζ k‖ = 1) ∧
        (∀ k, Tendsto (fun n ↦ (ε (φ n) * δ (φ n))⁻¹ • (z k (φ n) - z k₀ (φ n))) atTop
          (𝓝 (ζ k))) ∧
        TendstoLocallyUniformly (fun n w ↦ u (φ n) (z k₀ (φ n) + (ε (φ n) * δ (φ n)) • w))
          (fun _ ↦ v w₀) atTop := by
  -- Apply the ghost component at colliding marks,
  -- `exists_strictMono_tendstoLocallyUniformly_comp_add_smul`, to the rescaled maps and marks.
  set y : κ → ℕ → E := fun k n ↦ (ε n)⁻¹ • (z k n - c n)
  have hy (k : κ) (n : ℕ) : c n + ε n • y k n = z k n := by
    simp only [y, smul_inv_smul₀ (hε n), add_sub_cancel]
  have hyne (n : ℕ) : y k₁ n ≠ y k₀ n := fun h ↦ hne n (by rw [← hy k₁ n, h, hy])
  obtain ⟨δ, hδ, hδ0, φ, hφ, ζ, hζ₀, hζ, hζ₁, hlim, hconv⟩ :=
    hu.exists_strictMono_tendstoLocallyUniformly_comp_add_smul hU hv hz hyne
  refine ⟨δ, hδ, hδ0, φ, hφ, ζ, hζ₀, hζ, hζ₁, fun k ↦ (hlim k).congr fun n ↦ ?_, ?_⟩
  · simp only [← smul_sub, smul_smul, sub_sub_sub_cancel_right, mul_inv, mul_comm]
  · convert hconv using 3 with n w
    rw [smul_add, ← add_assoc, hy, smul_smul]

end TendstoLocallyUniformlyOn

namespace TauCeti

/-! ### Marks in a neck between two levels -/

section Neck

variable {X : Type*} [PseudoMetricSpace X] {v : ι → E → X} {s : ι → E} {ε : ι → ℝ} {p : X}

/-- *A neck maps close to its node, on every annulus well inside it.* Suppose that the maps $`v(n)`
send the necks $`K \varepsilon_n \le \|w - s_n\| \le r` around centres $`s_n` close to a point
{lean}`p`: for every $`\eta > 0` there are $`K` and $`r > 0` with
$`\operatorname{dist}(v(n, w), p) < \eta` on that neck, eventually. Let annuli
$`a_n \le \|w - s_n\| \le b_n` have inner radii much larger than the scales,
$`a_n / \varepsilon_n \to \infty`, and outer radii $`b_n \to 0`. Then $`v(n)` converges to {lean}`p`
uniformly on these annuli. -/
theorem eventually_forall_dist_lt_of_neck
    (hneck : ∀ η > 0, ∃ K r, 0 < r ∧ ∀ᶠ n in l, ∀ w, K * ε n ≤ ‖w - s n‖ → ‖w - s n‖ ≤ r →
      dist (v n w) p < η)
    (hε : ∀ᶠ n in l, 0 < ε n) {a b : ι → ℝ} (ha : Tendsto (fun n ↦ a n / ε n) l atTop)
    (hb : Tendsto b l (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in l, ∀ w, a n ≤ ‖w - s n‖ → ‖w - s n‖ ≤ b n → dist (v n w) p < η := by
  obtain ⟨K, r, hr, h⟩ := hneck η hη
  filter_upwards [h, hε, ha.eventually_ge_atTop K, hb.eventually (gt_mem_nhds hr)]
    with n hn hεn hKa hbr w haw hwb
  exact hn w (((le_div_iff₀ hεn).1 hKa).trans haw) (hwb.trans hbr.le)

variable [NormedSpace ℝ E]

/-- *A mark in a neck converges to its node.* Under the neck hypothesis of
{name}`TauCeti.eventually_forall_dist_lt_of_neck`, let marks $`z_n` leave the level of scale
$`\varepsilon_n` around $`s_n` through its point at infinity,
$`\varepsilon_n^{-1} \cdot (z_n - s_n) \to \infty`, while $`z_n - s_n \to 0`, so that they stay in
the neck. Then their images $`v n z_n` converge to {lean}`p`. -/
theorem tendsto_comp_of_neck
    (hneck : ∀ η > 0, ∃ K r, 0 < r ∧ ∀ᶠ n in l, ∀ w, K * ε n ≤ ‖w - s n‖ → ‖w - s n‖ ≤ r →
      dist (v n w) p < η)
    (hε : ∀ᶠ n in l, 0 < ε n) {z : ι → E}
    (hz : Tendsto (fun n ↦ (ε n)⁻¹ • (z n - s n)) l (cobounded E))
    (hz₀ : Tendsto (fun n ↦ z n - s n) l (𝓝 0)) :
    Tendsto (fun n ↦ v n (z n)) l (𝓝 p) := by
  have ha : Tendsto (fun n ↦ ‖z n - s n‖ / ε n) l atTop := by
    refine (tendsto_norm_cobounded_atTop.comp hz).congr' ?_
    filter_upwards [hε] with n hn
    simp [norm_smul, abs_of_pos hn, div_eq_inv_mul]
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  filter_upwards [eventually_forall_dist_lt_of_neck hneck hε ha (by simpa using hz₀.norm) hη]
    with n hn using hn (z n) le_rfl le_rfl

/-- *The ghost component in a neck.* Under the neck hypothesis of
{name}`TauCeti.eventually_forall_dist_lt_of_neck`, let $`\tau_n` be intermediate scales, much larger
than $`\varepsilon_n`, $`\tau_n / \varepsilon_n \to \infty`, and tending to $`0`. Then the maps
rescaled at the centres by these scales, $`w \mapsto v n (s_n + \tau_n \cdot w)`, converge to the
constant map at {lean}`p`, locally uniformly off $`0`. So the neck, read at any intermediate scale,
is a constant component with its nodes at $`0`, towards the level of scale $`\varepsilon_n`, and at
infinity, towards the level below. -/
theorem tendstoLocallyUniformlyOn_comp_add_smul_of_neck
    (hneck : ∀ η > 0, ∃ K r, 0 < r ∧ ∀ᶠ n in l, ∀ w, K * ε n ≤ ‖w - s n‖ → ‖w - s n‖ ≤ r →
      dist (v n w) p < η)
    (hε : ∀ᶠ n in l, 0 < ε n) {τ : ι → ℝ} (hτε : Tendsto (fun n ↦ τ n / ε n) l atTop)
    (hτ : Tendsto τ l (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun n w ↦ v n (s n + τ n • w)) (fun _ ↦ p) l {0}ᶜ := by
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun η hη w₀ hw₀ ↦ ?_
  have hw₀' : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
  -- Near `w₀`, the rescaled points lie on the annuli `‖w₀‖ τₙ / 2 ≤ ‖w - sₙ‖ ≤ 2 ‖w₀‖ τₙ`.
  have hopen : IsOpen {w : E | ‖w₀‖ / 2 < ‖w‖ ∧ ‖w‖ < 2 * ‖w₀‖} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ⟨by linarith, by linarith⟩), ?_⟩
  have hτpos : ∀ᶠ n in l, 0 < τ n := by
    filter_upwards [hε, hτε.eventually_gt_atTop 0] with n hn hτn
    exact (div_pos_iff_of_pos_right hn).1 hτn
  have ha : Tendsto (fun n ↦ ‖w₀‖ / 2 * τ n / ε n) l atTop := by
    simpa only [mul_div_assoc] using hτε.const_mul_atTop (by positivity : 0 < ‖w₀‖ / 2)
  have hb : Tendsto (fun n ↦ 2 * ‖w₀‖ * τ n) l (𝓝 0) := by
    simpa using hτ.const_mul (2 * ‖w₀‖)
  filter_upwards [eventually_forall_dist_lt_of_neck hneck hε ha hb hη, hτpos] with n hn hτn w hw
  have hnorm : ‖s n + τ n • w - s n‖ = τ n * ‖w‖ := by
    rw [add_sub_cancel_left, norm_smul_of_nonneg hτn.le]
  rw [dist_comm]
  refine hn _ ?_ ?_ <;> rw [hnorm] <;> nlinarith [hw.1, hw.2]

/-- *The marks in a neck lie on a ghost component.* Under the neck hypothesis of
{name}`TauCeti.eventually_forall_dist_lt_of_neck`, along a sequence, let finitely many marks
$`z(k, n)` of a proper (for instance finite dimensional) domain lie in the neck:
$`\varepsilon_n^{-1} \cdot (z k n - s_n) \to \infty` and $`z k n - s_n \to 0` for every $`k`. Then
there are a subsequence and scales $`\tau_n > 0` along it, tending to $`0` with
$`\tau_n / \varepsilon_n \to \infty`, such that

* the marks rescaled at the centres by these scales, $`\tau_n^{-1} \cdot (z k n - s_n)`, converge to
  points $`\zeta k` of the closed unit ball, with $`\|\zeta k\| = 1` for some $`k`;
* the maps rescaled in the same way, $`w \mapsto v n (s_n + \tau_n \cdot w)`, converge to the
  constant map at {lean}`p`, locally uniformly off $`0`
  ({name}`TauCeti.tendstoLocallyUniformlyOn_comp_add_smul_of_neck`).

So the marks sit on a constant ghost component in the neck, with nodes at $`0` and at infinity and
at least one mark away from both. A mark with $`\zeta k \ne 0` lies on it at $`\zeta k`, with images
converging to {lean}`p`; marks with $`\zeta k = 0` lie deeper in the neck, where the construction
repeats; marks colliding at a point $`\zeta k \ne 0` are separated by a ghost component there
({name}`TendstoLocallyUniformlyOn.exists_strictMono_tendstoLocallyUniformly_comp_add_mul_smul`). -/
theorem exists_strictMono_tendstoLocallyUniformlyOn_comp_add_smul_of_neck [ProperSpace E]
    {v : ℕ → E → X} {s : ℕ → E} {ε : ℕ → ℝ}
    (hneck : ∀ η > 0, ∃ K r, 0 < r ∧ ∀ᶠ n in atTop, ∀ w, K * ε n ≤ ‖w - s n‖ → ‖w - s n‖ ≤ r →
      dist (v n w) p < η)
    (hε : ∀ᶠ n in atTop, 0 < ε n) {κ : Type*} [Finite κ] [Nonempty κ] {z : κ → ℕ → E}
    (hz : ∀ k, Tendsto (fun n ↦ (ε n)⁻¹ • (z k n - s n)) atTop (cobounded E))
    (hz₀ : ∀ k, Tendsto (fun n ↦ z k n - s n) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ τ n / ε (φ n)) atTop atTop ∧
      ∃ ζ : κ → E, (∀ k, ‖ζ k‖ ≤ 1) ∧ (∃ k, ‖ζ k‖ = 1) ∧
        (∀ k, Tendsto (fun n ↦ (τ n)⁻¹ • (z k (φ n) - s (φ n))) atTop (𝓝 (ζ k))) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ v (φ n) (s (φ n) + τ n • w)) (fun _ ↦ p) atTop
          {0}ᶜ := by
  obtain ⟨k₁⟩ := ‹Nonempty κ›
  -- From some index `N` on, the mark `z k₁ n` differs from the centre `sₙ`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hz k₁).eventually (eventually_ne_cobounded 0))
  have hne (n : ℕ) : z k₁ (n + N) - s (n + N) ≠ 0 := fun h ↦
    hN (n + N) (Nat.le_add_left N n) (by rw [h, smul_zero])
  -- Rescale the marks at the centres by their spread, with the centre itself as the mark `none`.
  obtain ⟨τ, hτ, hτ0, φ, hφ, ζ, hζ₀, hζ, ⟨o, ho⟩, hlim⟩ :=
    exists_strictMono_tendsto_smul_sub (z₀ := (0 : E)) (k₀ := none) (k₁ := some k₁)
      (z := fun o n ↦ Option.elim o 0 fun k ↦ z k (n + N) - s (n + N))
      (fun o ↦ o.casesOn tendsto_const_nhds fun k ↦ (hz₀ k).comp (tendsto_add_atTop_nat N))
      hne
  have hlim' (k : κ) :
      Tendsto (fun n ↦ (τ (φ n))⁻¹ • (z k (φ n + N) - s (φ n + N))) atTop (𝓝 (ζ (some k))) := by
    simpa using hlim (some k)
  have hψ : StrictMono fun n ↦ φ n + N := fun _ _ h ↦ Nat.add_lt_add_right (hφ h) N
  -- The mark attaining the unit sphere is not the centre, and its distance to the centre is much
  -- larger than `εₙ`, so the spread is too.
  obtain ⟨k₂, rfl⟩ : ∃ k, o = some k := by
    cases o with
    | none => rw [hζ₀, norm_zero] at ho; exact absurd ho zero_ne_one
    | some k => exact ⟨k, rfl⟩
  have hεψ : ∀ᶠ n in atTop, 0 < ε (φ n + N) := hψ.tendsto_atTop.eventually hε
  have hτε : Tendsto (fun n ↦ τ (φ n) / ε (φ n + N)) atTop atTop := by
    refine (tendsto_atTop_iff_of_tendsto_div_nhds_one ?_).1
      (tendsto_norm_cobounded_atTop.comp ((hz k₂).comp hψ.tendsto_atTop))
    refine ((hlim' k₂).norm.congr' ?_).trans (by rw [ho])
    filter_upwards [hεψ] with n hn
    simp only [comp_apply, norm_smul, norm_inv, Real.norm_of_nonneg (hτ _).le,
      Real.norm_of_nonneg hn.le]
    field_simp [(hτ (φ n)).ne']
  refine ⟨_, hψ, fun n ↦ τ (φ n), fun n ↦ hτ _, hτ0.comp hφ.tendsto_atTop, hτε,
    fun k ↦ ζ (some k), fun k ↦ hζ _, ⟨k₂, ho⟩, hlim', ?_⟩
  exact tendstoLocallyUniformlyOn_comp_add_smul_of_neck
    (fun η hη ↦ (hneck η hη).imp fun K ⟨r, hr, h⟩ ↦ ⟨r, hr, hψ.tendsto_atTop.eventually h⟩)
    hεψ hτε (hτ0.comp hφ.tendsto_atTop)

end Neck

end TauCeti
