/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Localization
public import TauCeti.Topology.Sets.KuratowskiLimit

import TauCeti.Topology.MetricSpace.Closeds
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of the zero sets and the vacuum away from them

Consider solutions of the Seiberg–Witten equations on a symplectic four-manifold $`X` at parameters
$`r_i \to \infty`, with length scales $`h_i \to 0` (for instance $`h_i = (2 r_i)^{-1/2}`),
normalized spinors $`\chi_i = \alpha_i u_0 + \beta_i`, $`s_i = |\alpha_i|^2` and zero sets
$`Z_i = \alpha_i^{-1}(0)`. The manifold $`X` need not be compact. Its topology has a countable
basis, so a subsequence of the zero sets converges in the sense of Kuratowski to a closed set $`Z`
({name}`TauCeti.exists_strictMono_isKuratowskiLimit`, {name}`TauCeti.IsKuratowskiLimit.isClosed`):
every neighbourhood of a point of $`Z` eventually meets $`Z_i`, and every point outside $`Z` has a
neighbourhood that $`Z_i` eventually misses. When $`X` is compact this is convergence in the
Hausdorff distance on {name}`TopologicalSpace.Closeds` of $`X`
({name}`TauCeti.isKuratowskiLimit_iff_tendsto`). This file shows that, when the off-zero bound of
{name}`TauCeti.SeibergWitten.exists_forall_exists_dist_le_of_le`

$`w_+ \le (C / r) w_+ + C / r + C \exp(-c R / h)`,  $`w_+ = \max(1 - |\alpha|^2, 0)`,

holds with constants independent of $`i`, the solutions approach the vacuum $`|\alpha| = 1`
uniformly on compact sets away from $`Z`, and the regions where $`|\alpha|` is small concentrate at
$`Z`.

* *Compact-set vacuum.* If $`K` is compact and disjoint from $`Z`, then for every $`\sigma < 1`,
  eventually $`\sigma < |\alpha_i|^2` on all of $`K`
  ({forward}`TauCeti.SeibergWitten.eventually_forall_lt_of_isKuratowskiLimit`). With the upper bound
  $`|\alpha_i|^2 \le |\alpha_i|^2 + |\beta_i|^2 \le 1 + C' / r_i` this means $`|\alpha_i|^2 \to 1`
  uniformly on $`K` ({forward}`TauCeti.SeibergWitten.tendstoUniformlyOn_of_isKuratowskiLimit`).
  Pointwise, every point off $`Z` has a neighbourhood on which eventually $`\sigma < |\alpha_i|^2`
  ({forward}`TauCeti.SeibergWitten.exists_mem_nhds_eventually_forall_lt_of_isKuratowskiLimit`).
* *Support convergence.* For $`0 \le \sigma < 1`, the sublevel sets $`\{|\alpha_i|^2 \le \sigma\}`,
  which contain the zero sets, converge to the same limit $`Z` in the sense of Kuratowski
  ({forward}`TauCeti.SeibergWitten.isKuratowskiLimit_setOf_le`), and their closures converge to $`Z`
  in the Hausdorff distance when the zero sets do
  ({forward}`TauCeti.SeibergWitten.tendsto_closure_setOf_le_of_tendsto`): every point where
  $`|\alpha_i|^2 \le \sigma` lies within a fixed multiple of $`h_i` of $`Z_i`. When the cutoff
  $`\chi` equals one above $`\sigma`, these sets contain the supports of the cutoff currents
  $`\Theta_i = i F_{a_i} + d(\chi(|\alpha_i|^2) \tau_i)`, which therefore eventually miss every
  compact set disjoint from $`Z`
  ({forward}`TauCeti.SeibergWitten.eventually_disjoint_tsupport_cutoffCurrent`). This is what places
  the support of a weak limit of the currents $`\Theta_i / 2\pi` inside $`Z`.
* *Limits of points of small modulus.* If $`x_i \to x` and $`|\alpha_i(x_i)|^2 \le \sigma` for some
  fixed $`\sigma < 1`, then $`x \in Z`
  ({forward}`TauCeti.SeibergWitten.mem_of_isKuratowskiLimit_of_tendsto`). In particular points at
  which point constraints force $`|\alpha_i|` to be small lie, in the limit, on $`Z`.

The statements are for an arbitrary metric space and an arbitrary filter, so they apply to the
manifold with a distance inducing its topology, along any subsequence. The analytic input is the
off-zero bound, taken as a hypothesis as in
{module}`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Localization`. For a family of solutions in a
flat chart satisfying the uniform bounds of
{module -checked}`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.UniformLocalization`, the off-zero
bound is proved there
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.UniformLocalization")}`TauCeti.SeibergWitten.exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp`),
together with the consequences of this file for such families.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Seiberg–Witten invariants and pseudo-holomorphic subvarieties for self-dual,
  harmonic 2-forms*, Geom. Topol. 3 (1999), 167–210.
* K. Kuratowski, _Topology_, Vol. I, Academic Press, 1966, §29.
-/

public section

open Filter Metric Real Set TopologicalSpace Topology

namespace TauCeti.SeibergWitten

variable {X : Type*} [MetricSpace X] {ι : Type*} {l : Filter ι} {s : ι → X → ℝ}
  {r h : ι → ℝ}

/-- *The compact-set vacuum.* Let $`\sigma < 1` and $`c > 0`, and let the sets $`Z_i` converge in
the sense of Kuratowski to {lean}`Z₀` along {lean}`l`, while $`r i \to \infty` and $`h i \to 0^+`.
Let {lean}`K` be compact and disjoint from {lean}`Z₀`. If eventually the off-zero bound
$`\max(1 - s(i, x), 0) \le (C / r(i)) \max(1 - s(i, x), 0) + C / r(i) + C \exp(-c R / h(i))` holds
at every point $`x` of {lean}`K`, for every radius $`R \ge c_0 h i` of an open ball about $`x`
missing $`Z_i`, then eventually $`\sigma < s i x` for every $`x \in K`. -/
theorem eventually_forall_lt_of_isKuratowskiLimit {Z : ι → Set X} {Z₀ : Set X} (C c c₀ : ℝ)
    (hc : 0 < c) {σ : ℝ} (hσ : σ < 1) (hr : Tendsto r l atTop) (hh : Tendsto h l (𝓝 0))
    (hZ : IsKuratowskiLimit l Z Z₀) {K : Set X} (hK : IsCompact K) (hKZ : Disjoint K Z₀)
    (hh₀ : ∀ᶠ i in l, 0 < h i)
    (hbound : ∀ᶠ i in l, ∀ x ∈ K, ∀ R, c₀ * h i ≤ R → (∀ z ∈ Z i, R ≤ dist x z) →
      max (1 - s i x) 0 ≤ C / r i * max (1 - s i x) 0 + C / r i + C * exp (-(c * R / h i))) :
    ∀ᶠ i in l, ∀ x ∈ K, σ < s i x := by
  obtain ⟨K₀, r₀, -, hK₀⟩ := exists_forall_exists_dist_le_of_le C c c₀ hc hσ
  obtain ⟨δ, hδ, hsep⟩ := hK.exists_pos_eventually_le_dist_of_isKuratowskiLimit hZ hKZ
  have hsmall : ∀ᶠ i in l, K₀ * h i < δ := by
    have := hh.const_mul K₀
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [hr.eventually_ge_atTop r₀, hh₀, hbound, hsep, hsmall]
    with i hri hhi hbi hsepi hsmalli x hx
  by_contra! hle
  -- A point with `s i x ≤ σ` lies within `K₀ h i < δ` of `Z i`, but `K` is `δ`-far from `Z i`.
  obtain ⟨z, hz, hxz⟩ := hK₀ (s i) (Z i) (r i) (h i) hri hhi x (hbi x hx) hle
  linarith [hsepi x hx z hz]

/-- *Uniform convergence to the vacuum on compact sets.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.eventually_forall_lt_of_isKuratowskiLimit`, if moreover eventually
$`s i x \le 1 + C' / r i` on {lean}`K` (as for
$`s = |\alpha|^2 \le |\alpha|^2 + |\beta|^2 \le 1 + C' / r`), then $`s i \to 1` uniformly on
{lean}`K`. -/
theorem tendstoUniformlyOn_of_isKuratowskiLimit {Z : ι → Set X} {Z₀ : Set X} (C c c₀ C' : ℝ)
    (hc : 0 < c) (hr : Tendsto r l atTop) (hh : Tendsto h l (𝓝 0))
    (hZ : IsKuratowskiLimit l Z Z₀) {K : Set X} (hK : IsCompact K) (hKZ : Disjoint K Z₀)
    (hh₀ : ∀ᶠ i in l, 0 < h i)
    (hbound : ∀ᶠ i in l, ∀ x ∈ K, ∀ R, c₀ * h i ≤ R → (∀ z ∈ Z i, R ≤ dist x z) →
      max (1 - s i x) 0 ≤ C / r i * max (1 - s i x) 0 + C / r i + C * exp (-(c * R / h i)))
    (hupper : ∀ᶠ i in l, ∀ x ∈ K, s i x ≤ 1 + C' / r i) :
    TendstoUniformlyOn s (fun _ ↦ 1) l K := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  have hC' : Tendsto (fun i ↦ C' / r i) l (𝓝 0) := tendsto_const_nhds.div_atTop hr
  filter_upwards [eventually_forall_lt_of_isKuratowskiLimit C c c₀ hc (σ := 1 - ε / 2)
    (by linarith) hr hh hZ hK hKZ hh₀ hbound, hupper, hC'.eventually (gt_mem_nhds (half_pos hε))]
    with i hlow hupp hCi x hx
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hlow x hx, hupp x hx]

/-- Near a point {lean}`x` such that the sets $`Z_i` eventually miss a set {lean}`U` containing the
ball of radius {lean}`ε` about {lean}`x`, points of the ball of radius $`\varepsilon / 2` with
$`s i \le \sigma` eventually violate the off-zero bound: such a point lies within a fixed multiple
of $`h i \to 0` of $`Z_i`. -/
private lemma eventually_forall_mem_ball_not_le {Z : ι → Set X} (C c c₀ : ℝ) (hc : 0 < c)
    {σ : ℝ} (hσ : σ < 1) (hr : Tendsto r l atTop) (hh : Tendsto h l (𝓝 0))
    (hh₀ : ∀ᶠ i in l, 0 < h i) {x : X} {ε : ℝ} (hε : 0 < ε) {U : Set X} (hεU : ball x ε ⊆ U)
    (hZU : ∀ᶠ i in l, Disjoint (Z i) U) :
    ∀ᶠ i in l, ∀ y ∈ ball x (ε / 2), s i y ≤ σ →
      ¬ ∀ R, c₀ * h i ≤ R → (∀ z ∈ Z i, R ≤ dist y z) →
        max (1 - s i y) 0 ≤ C / r i * max (1 - s i y) 0 + C / r i + C * exp (-(c * R / h i)) := by
  obtain ⟨K₀, r₀, -, hK₀⟩ := exists_forall_exists_dist_le_of_le C c c₀ hc hσ
  have hsmall : ∀ᶠ i in l, K₀ * h i < ε / 2 := by
    have := hh.const_mul K₀
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hr.eventually_ge_atTop r₀, hh₀, hZU, hsmall]
    with i hri hhi hZi hsmalli y hy hys hby
  -- `y` lies within `K₀ h i < ε / 2` of a point `z ∈ Z i`, which then lies in `ball x ε ⊆ U`.
  obtain ⟨z, hz, hyz⟩ := hK₀ (s i) (Z i) (r i) (h i) hri hhi y hby hys
  refine Set.disjoint_left.1 hZi hz (hεU (mem_ball.2 ?_))
  linarith [dist_triangle z y x, dist_comm z y, mem_ball.1 hy]

/-- *The vacuum near a point off the limit of the zero sets.* Let $`\sigma < 1` and $`c > 0`, and
let the sets $`Z_i` converge in the sense of Kuratowski to {lean}`Z₀` along {lean}`l`, while
$`r i \to \infty` and $`h i \to 0^+`. If eventually the off-zero bound holds at every point where
$`s i \le \sigma`, then every point $`x \notin Z_0` has a neighbourhood on which eventually
$`\sigma < s i`. -/
theorem exists_mem_nhds_eventually_forall_lt_of_isKuratowskiLimit {Z : ι → Set X} {Z₀ : Set X}
    (C c c₀ : ℝ) (hc : 0 < c) {σ : ℝ} (hσ : σ < 1) (hr : Tendsto r l atTop)
    (hh : Tendsto h l (𝓝 0)) (hZ : IsKuratowskiLimit l Z Z₀) (hh₀ : ∀ᶠ i in l, 0 < h i)
    (hbound : ∀ᶠ i in l, ∀ x, s i x ≤ σ → ∀ R, c₀ * h i ≤ R → (∀ z ∈ Z i, R ≤ dist x z) →
      max (1 - s i x) 0 ≤ C / r i * max (1 - s i x) 0 + C / r i + C * exp (-(c * R / h i)))
    {x : X} (hx : x ∉ Z₀) : ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ U, σ < s i y := by
  obtain ⟨U, hU, hZU⟩ := hZ.exists_mem_nhds_eventually_disjoint x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ball x (ε / 2), ball_mem_nhds x (half_pos hε), ?_⟩
  filter_upwards [eventually_forall_mem_ball_not_le (s := s) C c c₀ hc hσ hr hh hh₀ hε hεU hZU,
    hbound] with i hi hbi y hy
  by_contra! hys
  exact hi y hy hys (hbi y hys)

/-- *The sublevel sets have the same Kuratowski limit as the zero sets.* Let $`\sigma < 1` and
$`c > 0`, and let the sets $`Z_i` converge in the sense of Kuratowski to {lean}`Z₀` along {lean}`l`,
while $`r i \to \infty` and $`h i \to 0^+`. Suppose that eventually $`s i \le \sigma` on $`Z_i` (as
for $`s = |\alpha|^2` vanishing on the zero set {lean}`Z` of $`\alpha`, when $`\sigma \ge 0`), and
the off-zero bound holds at every point of these sublevel sets. Then the sublevel sets
$`\{x \mid s(i, x) \le \sigma\}` also converge to {lean}`Z₀` in the sense of Kuratowski. -/
theorem isKuratowskiLimit_setOf_le {Z : ι → Set X} {Z₀ : Set X} (C c c₀ : ℝ) (hc : 0 < c)
    {σ : ℝ} (hσ : σ < 1) (hr : Tendsto r l atTop) (hh : Tendsto h l (𝓝 0))
    (hZ : IsKuratowskiLimit l Z Z₀) (hh₀ : ∀ᶠ i in l, 0 < h i)
    (hZs : ∀ᶠ i in l, ∀ z ∈ Z i, s i z ≤ σ)
    (hbound : ∀ᶠ i in l, ∀ x, s i x ≤ σ → ∀ R, c₀ * h i ≤ R → (∀ z ∈ Z i, R ≤ dist x z) →
      max (1 - s i x) 0 ≤ C / r i * max (1 - s i x) 0 + C / r i + C * exp (-(c * R / h i))) :
    IsKuratowskiLimit l (fun i ↦ {x | s i x ≤ σ}) Z₀ where
  eventually_inter_nonempty x hx U hU := by
    filter_upwards [hZ.eventually_inter_nonempty x hx U hU, hZs] with i hi hZsi
    exact hi.mono (Set.inter_subset_inter_left _ fun z hz ↦ hZsi z hz)
  exists_mem_nhds_eventually_disjoint x hx := by
    obtain ⟨U, hU, hsU⟩ := exists_mem_nhds_eventually_forall_lt_of_isKuratowskiLimit C c c₀ hc hσ
      hr hh hZ hh₀ hbound hx
    exact ⟨U, hU, hsU.mono fun i hi ↦ Set.disjoint_right.2 fun y hy hys ↦ (hi y hy).not_ge hys⟩

/-- *Limits of points of small modulus lie on the limit of the zero sets.* Let $`\sigma < 1` and
$`c > 0`, let the sets $`Z_i` converge in the sense of Kuratowski to {lean}`Z₀` along a nontrivial
filter {lean}`l`, while $`r i \to \infty` and $`h i \to 0^+`, and let points $`x i \to x`. If
eventually $`s(i, x(i)) \le \sigma` and the off-zero bound holds at $`x(i)`, then $`x \in Z_0`. -/
theorem mem_of_isKuratowskiLimit_of_tendsto [l.NeBot] {Z : ι → Set X} {Z₀ : Set X} (C c c₀ : ℝ)
    (hc : 0 < c) {σ : ℝ} (hσ : σ < 1) (hr : Tendsto r l atTop) (hh : Tendsto h l (𝓝 0))
    (hZ : IsKuratowskiLimit l Z Z₀) (hh₀ : ∀ᶠ i in l, 0 < h i) {y : ι → X} {x : X}
    (hyx : Tendsto y l (𝓝 x)) (hys : ∀ᶠ i in l, s i (y i) ≤ σ)
    (hbound : ∀ᶠ i in l, ∀ R, c₀ * h i ≤ R → (∀ z ∈ Z i, R ≤ dist (y i) z) →
      max (1 - s i (y i)) 0 ≤
        C / r i * max (1 - s i (y i)) 0 + C / r i + C * exp (-(c * R / h i))) :
    x ∈ Z₀ := by
  by_contra hx
  obtain ⟨U, hU, hZU⟩ := hZ.exists_mem_nhds_eventually_disjoint x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨i, hi, hyi, hysi, hbi⟩ :=
    ((eventually_forall_mem_ball_not_le (s := s) C c c₀ hc hσ hr hh hh₀ hε hεU hZU).and
      ((hyx.eventually (ball_mem_nhds x (half_pos hε))).and (hys.and hbound))).exists
  exact hi (y i) hyi hysi hbi

/-- *The sublevel sets converge to the limit of the zero sets.* Let $`\sigma < 1` and $`c > 0`, and
let closed sets $`Z_i` converge in the Hausdorff distance to {lean}`Z₀` along {lean}`l`, while
$`r i \to \infty` and $`h i \to 0^+`. Suppose that eventually $`s i \le \sigma` on $`Z_i` (as for
$`s = |\alpha|^2` vanishing on the zero set {lean}`Z` of $`\alpha`, when $`\sigma \ge 0`), and the
off-zero bound holds at every point of these sublevel sets. Then the closures of the sublevel sets
$`\{x \mid s(i, x) \le \sigma\}` also converge to {lean}`Z₀`. -/
theorem tendsto_closure_setOf_le_of_tendsto {Z : ι → Closeds X} {Z₀ : Closeds X} (C c c₀ : ℝ)
    (hc : 0 < c) {σ : ℝ} (hσ : σ < 1)
    (hr : Tendsto r l atTop) (hh : Tendsto h l (𝓝 0)) (hZ : Tendsto Z l (𝓝 Z₀))
    (hh₀ : ∀ᶠ i in l, 0 < h i) (hZs : ∀ᶠ i in l, ∀ z ∈ Z i, s i z ≤ σ)
    (hbound : ∀ᶠ i in l, ∀ x, s i x ≤ σ → ∀ R, c₀ * h i ≤ R → (∀ z ∈ Z i, R ≤ dist x z) →
      max (1 - s i x) 0 ≤ C / r i * max (1 - s i x) 0 + C / r i + C * exp (-(c * R / h i))) :
    Tendsto (fun i ↦ Closeds.closure {x | s i x ≤ σ}) l (𝓝 Z₀) := by
  obtain ⟨K₀, r₀, -, hK₀⟩ := exists_forall_exists_dist_le_of_le C c c₀ hc hσ
  have hK₀h : Tendsto (fun i ↦ ENNReal.ofReal (K₀ * h i)) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hh.const_mul K₀)
  refine EMetric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  filter_upwards [hr.eventually_ge_atTop r₀, hh₀, hZs, hbound,
    hK₀h.eventually (gt_mem_nhds hε₂), EMetric.tendsto_nhds.1 hZ _ hε₂]
    with i hri hhi hZsi hbi hsmall hZi
  -- The sublevel set and `Z i` are within Hausdorff distance `K₀ h i` of each other.
  have hsub : hausdorffEDist {x | s i x ≤ σ} (Z i : Set X) ≤ ENNReal.ofReal (K₀ * h i) := by
    refine hausdorffEDist_le_of_mem_edist (fun x hx ↦ ?_) fun z hz ↦ ⟨z, hZsi z hz, by simp⟩
    obtain ⟨z, hz, hxz⟩ := hK₀ (s i) (Z i) (r i) (h i) hri hhi x (hbi x hx) hx
    exact ⟨z, hz, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxz⟩
  rw [Closeds.edist_eq, Closeds.coe_closure, hausdorffEDist_closure_left]
  calc hausdorffEDist {x | s i x ≤ σ} (Z₀ : Set X)
      ≤ hausdorffEDist {x | s i x ≤ σ} (Z i : Set X) + hausdorffEDist (Z i : Set X) Z₀ :=
        hausdorffEDist_triangle
    _ < ε / 2 + ε / 2 := by
        rw [Closeds.edist_eq] at hZi
        exact ENNReal.add_lt_add_of_le_of_lt (hsub.trans_lt hsmall).ne_top
          (hsub.trans hsmall.le) hZi
    _ = ε := ENNReal.add_halves ε

/-- *The supports of the cutoff currents concentrate at the limit of the zero sets.* Let
$`\Theta_i = i F_{a_i} + d(\chi(|\alpha_i|^2) \tau_i)` be cutoff currents in a chart {lean}`E`,
built with a cutoff {lean}`χ` equal to one above a threshold $`0 \le \sigma < 1`, let the sets
$`Z_i` converge in the sense of Kuratowski to {lean}`Z₀` along {lean}`l`, while $`r i \to \infty`
and $`h i \to 0^+`, and let {lean}`K` be compact and disjoint from {lean}`Z₀`. If eventually the
off-zero bound for $`s = |\alpha_i|^2` holds at every point of {lean}`K`, then eventually the
support of $`\Theta i` is disjoint from {lean}`K`. -/
theorem eventually_disjoint_tsupport_cutoffCurrent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {χ : ℝ → ℝ} {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → E → ℂ}
    {Z : ι → Set E} {Z₀ : Set E} (C c c₀ : ℝ) (hc : 0 < c)
    (hα : ∀ i, ContDiff ℝ 2 (α i))
    {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hχ : EqOn χ 1 (Ioi σ))
    (hr : Tendsto r l atTop) (hh : Tendsto h l (𝓝 0)) (hZ : IsKuratowskiLimit l Z Z₀)
    {K : Set E} (hK : IsCompact K) (hKZ : Disjoint K Z₀) (hh₀ : ∀ᶠ i in l, 0 < h i)
    (hbound : ∀ᶠ i in l, ∀ x ∈ K, ∀ R, c₀ * h i ≤ R → (∀ z ∈ Z i, R ≤ dist x z) →
      max (1 - Complex.normSq (α i x)) 0 ≤
        C / r i * max (1 - Complex.normSq (α i x)) 0 + C / r i + C * exp (-(c * R / h i))) :
    ∀ᶠ i in l, Disjoint K (tsupport (cutoffCurrent χ (b i) (α i))) := by
  filter_upwards [eventually_forall_lt_of_isKuratowskiLimit
    (s := fun i x ↦ Complex.normSq (α i x)) C c c₀ hc hσ₁ hr hh hZ hK hKZ hh₀ hbound] with i hi
  refine Set.disjoint_left.2 fun x hx hxΘ ↦ ?_
  have := tsupport_cutoffCurrent_subset hσ₀ (hα i) hχ hxΘ
  exact (hi x hx).not_ge this

end TauCeti.SeibergWitten
