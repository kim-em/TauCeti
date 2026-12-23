/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Product
public import TauCeti.Analysis.InnerProductSpace.Graph.Patch
public import TauCeti.Analysis.Sobolev.LipschitzDomain.SegmentChain
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Hölder spaces $`C^{k,\alpha}(\Omega)` and interpolation inequalities on a bounded Lipschitz domain

On a convex open set, the derivative fields of an element of $`C^{k,\alpha}(\Omega)` below the top
order are $`\alpha`-Hölder for $`\alpha \le 1`, by the mean value inequality, and so
$`C^{k+1,\alpha}(\Omega) \subseteq C^{k,\alpha}(\Omega)`
({name}`TauCeti.CkHolderSpaceOn.inclusionSuccL`). On a general open set this fails across a slit,
even when the set is connected
({name (scope := "TauCeti.Analysis.Holder.OpenSet.SlitAnnulus")}`TauCeti.not_exists_ckHolderSpaceOn_zero_eq_arg`).
This file proves both statements on a bounded Lipschitz domain, which need not be convex: nearby
points of such a domain are joined inside it by three segments of total length comparable to their
distance ({name}`Set.IsLipschitzDomain.exists_segment_chain`), and the mean value inequality along
them bounds the increments of each lower derivative field at small scales. The same Hölder bounds
give the order-$`k` Leibniz estimate
$`\|B(f, g)\|_{C^{k,\alpha}(\Omega)} \le C \|B\| \|f\|_{C^{k,\alpha}(\Omega)} \|g\|_{C^{k,\alpha}(\Omega)}`
for a continuous bilinear map $`B`, so that coefficients in $`C^{k,\alpha}(\Omega)` act on
$`C^{k,\alpha}(\Omega)` by bounded multiplication. The domains of the global Schauder theory,
bounded domains with $`C^{k,\alpha}` boundary for $`k \ge 1`, are bounded Lipschitz domains.

The same geometry gives the interpolation inequalities up to the boundary: for $`u` of class $`C^2`
on $`\Omega` with $`\|u\| \le M` and $`D^2u` $`\alpha`-Hölder with constant $`V` on $`\Omega`, and
every $`0 < \varepsilon \le 1`,

$`\|Du(x)\| \le C (\varepsilon^{-1} M + \varepsilon^{1 + \alpha} V)` and
$`\|D^2u(x)\| \le C (\varepsilon^{-2} M + \varepsilon^{\alpha} V)` for $`x \in \Omega`,

with $`C` depending only on $`\Omega`. The interior forms
({name}`HolderOnWith.norm_fderiv_le_of_contDiffOn`,
{name}`HolderOnWith.norm_iteratedFDeriv_two_le_of_contDiffOn`) need a ball of radius comparable to
$`\varepsilon` about $`x` inside $`\Omega`. Near the boundary, $`B(x, \varepsilon)` still contains a
ball in $`\Omega` of radius comparable to $`\varepsilon` (the interior corkscrew condition,
{name}`Set.IsLipschitzDomain.exists_closedBall_subset_inter_ball`); the Hölder bound on $`D^2u`
carries the Hessian estimate from its centre back to $`x`, and the mean value inequality along a
short chain of segments in $`\Omega` carries the gradient estimate. With $`\varepsilon` small, these
bounds let a global Schauder estimate absorb the norms of $`Du` and $`D^2u` on its right side,
leaving only the supremum of $`\|u\|` there.

## Main declarations

* {forward}`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le`: there is a constant $`C`,
  depending only on $`\Omega` and $`\alpha`, such that every map with $`\|g\| \le M` and
  $`\|\operatorname{fderiv}(\mathbb{R}, g)\| \le L` on $`\Omega` is $`\alpha`-Hölder on $`\Omega`
  with constant $`C(L + M)`.
* {forward}`Set.IsLipschitzDomain.exists_holderOnWith_of_holderOnWith_fderiv`: a bounded
  differentiable map on $`\Omega` with Hölder derivative is $`\alpha`-Hölder on $`\Omega`.
* {forward}`Set.HasLipschitzGraphBoundary.exists_holderOnWith_and_holderOnWith_fderiv_of_norm_le`:
  on a bounded set $`\Omega` with Lipschitz graph boundary, bounds $`N` on $`\|\varphi\|`,
  $`\|D\varphi\|` and $`\|D^2\varphi\|` on $`\Omega` make $`\varphi` and $`D\varphi`
  $`\alpha`-Hölder on $`\Omega` with constant $`C N`.
* {forward}`Set.IsLipschitzDomain.exists_norm_iteratedFDeriv_two_le` and
  {forward}`Set.IsLipschitzDomain.exists_norm_fderiv_le`: the interpolation inequalities for the
  Hessian and the gradient on a bounded Lipschitz domain.
* {forward}`TauCeti.CkHolderSpaceOn.exists_holderOnWith_iteratedFDeriv_of_isLipschitzDomain`: there
  is a constant $`C`, depending only on $`\Omega` and $`\alpha`, such that every derivative field
  through order $`k` of every $`f \in C^{k,\alpha}(\Omega)` is $`\alpha`-Hölder on $`\Omega` with
  constant $`C \|f\|`.
* {forward}`TauCeti.CkHolderSpaceOn.inclusionSuccLOfIsLipschitzDomain`: the inclusion
  $`C^{k+1,\alpha}(\Omega) \to C^{k,\alpha}(\Omega)` as a continuous linear map, built by
  {name}`TauCeti.CkHolderSpaceOn.inclusionSuccLOfHolderOnWith` from that constant.
* {forward}`ContinuousLinearMap.compCkHolderOn₂OfIsLipschitzDomain`: pointwise application of a
  continuous bilinear map $`B` to $`C^{k,\alpha}(\Omega)`, as a continuous bilinear map, built by
  {name}`ContinuousLinearMap.compCkHolderOn₂OfHolderOnWith` from that constant.
* {forward}`ContinuousLinearMap.exists_norm_compCkHolderOn₂OfIsLipschitzDomain_apply_le`: the
  order-$`k` Leibniz estimate on a bounded Lipschitz domain, with a constant independent of $`B` and
  of the factors.

## References

* D. Gilbarg and N. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 4.1, and Section 6.8 (Lemma 6.35: the global interpolation inequalities, there on
  domains with $`C^{k,\alpha}` boundary).
-/

public section

noncomputable section

open Metric TopologicalSpace
open scoped NNReal

universe u v w

variable {α : ℝ≥0} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E']

namespace Set.IsLipschitzDomain

/-- On a bounded Lipschitz domain and for $`\alpha \le 1`, there is a constant $`C`, depending only
on {lean}`Ω` and {lean}`α`, such that every map $`g` differentiable on {lean}`Ω` with $`\|g\| \le M`
and $`\|\operatorname{fderiv}(\mathbb{R}, g)\| \le L` on {lean}`Ω` is {lean}`α`-Hölder on {lean}`Ω`
with constant $`C(L + M)`. On a convex set the mean value inequality gives this directly
({name}`Convex.lipschitzOnWith_of_nnNorm_fderiv_le` and
{name}`LipschitzOnWith.holderOnWith_of_norm_le`). -/
theorem exists_holderOnWith_of_norm_fderiv_le {Ω : Set E} (hΩ : Ω.IsLipschitzDomain E')
    (hb : Bornology.IsBounded Ω) (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G} {M L : ℝ≥0},
      (∀ x ∈ Ω, DifferentiableAt ℝ g x) → (∀ x ∈ Ω, ‖g x‖ ≤ M) →
        (∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ L) → HolderOnWith (C * (L + M)) α g Ω := by
  obtain ⟨C₀, δ, hδ, hnear⟩ := hΩ.exists_dist_le_of_norm_fderiv_le hb
  refine ⟨C₀ * δ ^ (1 - (α : ℝ)) + 2 * δ ^ (-(α : ℝ)), fun {G} _ _ g M L hdiff hval hder ↦ ?_⟩
  have hfar : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (g x) (g y) ≤ ((2 * M : ℝ≥0) : ℝ) := by
    intro x hx y hy
    rw [dist_eq_norm]
    push_cast
    linarith [norm_sub_le (g x) (g y), hval x hx, hval y hy]
  refine (HolderOnWith.of_le_of_dist_le (K := L * C₀) (β := 1) (fun x hx y hy hxy ↦ ?_) hfar hα
    hδ).mono_const ?_
  · rw [NNReal.coe_one, Real.rpow_one, NNReal.coe_mul, mul_comm (L : ℝ)]
    exact hnear hdiff hder x hx y hy hxy
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [mul_nonneg (mul_nonneg M.coe_nonneg C₀.coe_nonneg)
      (Real.rpow_nonneg δ.coe_nonneg (1 - (α : ℝ))),
    mul_nonneg L.coe_nonneg (Real.rpow_nonneg δ.coe_nonneg (-(α : ℝ)))]

/-- On a bounded Lipschitz domain and for $`\alpha \le 1`, a map {lean}`g` that is differentiable
and bounded on {lean}`Ω`, with {lean}`fderiv ℝ g` Hölder on {lean}`Ω` for some exponent, is
{lean}`α`-Hölder on {lean}`Ω`: its derivative is bounded, being Hölder on a bounded set, so
{name}`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le` applies. -/
theorem exists_holderOnWith_of_holderOnWith_fderiv {Ω : Set E} (hΩ : Ω.IsLipschitzDomain E')
    (hb : Bornology.IsBounded Ω) (hα : α ≤ 1) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : E → G} {M : ℝ} {β K : ℝ≥0} (hd : ∀ x ∈ Ω, DifferentiableAt ℝ g x)
    (hM : ∀ x ∈ Ω, ‖g x‖ ≤ M) (hg : HolderOnWith K β (fderiv ℝ g) Ω) :
    ∃ C : ℝ≥0, HolderOnWith C α g Ω := by
  obtain ⟨C, hC⟩ := hΩ.exists_holderOnWith_of_norm_fderiv_le hb hα
  obtain ⟨L, hL⟩ := (hg.isBounded_image hb).exists_norm_le
  exact ⟨_, hC (M := M.toNNReal) (L := L.toNNReal) hd
    (fun x hx => (hM x hx).trans (Real.le_coe_toNNReal _))
    fun x hx => (hL _ (Set.mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal _)⟩

/-- *Interpolation inequality for the Hessian on a bounded Lipschitz domain.* There is a constant
$`C`, depending only on {lean}`Ω`, such that for every $`u` of class $`C^2` on {lean}`Ω` with
$`\|u\| \le M` on {lean}`Ω` and $`D^2u` $`\alpha`-Hölder with constant $`V` on {lean}`Ω`, and every
$`0 < \varepsilon \le 1`,

$`\|D^2u(x)\| \le C (\varepsilon^{-2} M + \varepsilon^{\alpha} V)` for every $`x \in \Omega`.

Compare {name}`HolderOnWith.norm_iteratedFDeriv_two_le_of_contDiffOn`, the same bound at the centre
of a ball contained in the set: by the interior corkscrew condition
({name}`Set.IsLipschitzDomain.exists_closedBall_subset_inter_ball`), the ball $`B(x, \varepsilon)`
contains a ball in {lean}`Ω` of radius comparable to $`\varepsilon`, and the Hölder bound on $`D^2u`
carries the estimate at its centre back to $`x`. -/
theorem exists_norm_iteratedFDeriv_two_le {Ω : Set E} (hΩ : Ω.IsLipschitzDomain E')
    (hb : Bornology.IsBounded Ω) :
    ∃ C : ℝ≥0, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}
      {α M V : ℝ≥0}, ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, ‖u x‖ ≤ M) →
        HolderOnWith V α (iteratedFDeriv ℝ 2 u) Ω → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M / ε ^ 2 + V * ε ^ (α : ℝ)) := by
  obtain ⟨c, hc0, hc1, hball⟩ :=
    hΩ.exists_closedBall_subset_inter_ball hb.isCompact_frontier one_pos
  refine ⟨⟨8 / c ^ 2 + 4, by positivity⟩, fun {F} _ _ u α M V hu hM hV ε hε hε1 x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hball x (subset_closure hx) ε hε hε1
  have hyΩ : y ∈ Ω ∩ ball x ε := hy (mem_closedBall_self (by positivity))
  -- The interior interpolation inequality at the centre `y`, on a ball of radius `2 (c ε / 2)`.
  have hy2 := HolderOnWith.norm_iteratedFDeriv_two_le_of_contDiffOn hΩ.isOpen hu subset_rfl hV
    (fun z hz ↦ hM z hz) (ε := c * ε / 2) (by positivity)
    (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hy.trans inter_subset_left)
  -- The Hölder bound on `D²u` between `x` and `y`.
  have hxy : ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ V * ε ^ (α : ℝ) := by
    rw [← dist_eq_norm]
    exact (hV.dist_le hx hyΩ.1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
      (by simpa [dist_comm] using (mem_ball.1 hyΩ.2).le) α.coe_nonneg) V.coe_nonneg)
  have hpow : (c * ε / 2) ^ (α : ℝ) ≤ ε ^ (α : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) α.coe_nonneg
  have hM2 : 2 * (M : ℝ) / (c * ε / 2) ^ 2 = 8 / c ^ 2 * (M / ε ^ 2) := by
    field_simp
    ring
  have hε2 : 0 ≤ (M : ℝ) / ε ^ 2 := by positivity
  have hεα : 0 ≤ (V : ℝ) * ε ^ (α : ℝ) := by positivity
  calc ‖iteratedFDeriv ℝ 2 u x‖
      ≤ ‖iteratedFDeriv ℝ 2 u y‖ + ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ 8 / c ^ 2 * (M / ε ^ 2) + 3 * V * ε ^ (α : ℝ) + V * ε ^ (α : ℝ) := by
        rw [← hM2]
        nlinarith [mul_le_mul_of_nonneg_left hpow V.coe_nonneg]
    _ ≤ (8 / c ^ 2 + 4) * (M / ε ^ 2 + V * ε ^ (α : ℝ)) := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 / c ^ 2) hεα]

/-- *Interpolation inequality for the gradient on a bounded Lipschitz domain.* There is a constant
$`C`, depending only on {lean}`Ω`, such that for every $`u` of class $`C^2` on {lean}`Ω` with
$`\|u\| \le M` on {lean}`Ω` and $`D^2u` $`\alpha`-Hölder with constant $`V` on {lean}`Ω`, and every
$`0 < \varepsilon \le 1`,

$`\|Du(x)\| \le C (\varepsilon^{-1} M + \varepsilon^{1 + \alpha} V)` for every $`x \in \Omega`.

Compare {name}`HolderOnWith.norm_fderiv_le_of_contDiffOn`, the same bound at the centre of a ball
contained in the set. Here the bound at the centre $`y` of a ball in
$`\Omega \cap B(x, \varepsilon)` ({name}`Set.IsLipschitzDomain.exists_closedBall_subset_inter_ball`)
is carried back to $`x` along a chain of segments in {lean}`Ω` of length comparable to $`\|x - y\|`
({name}`Set.IsLipschitzDomain.exists_dist_le_of_norm_fderiv_le`), on which $`\|D^2u\|` is bounded by
{name}`Set.IsLipschitzDomain.exists_norm_iteratedFDeriv_two_le`. -/
theorem exists_norm_fderiv_le {Ω : Set E} (hΩ : Ω.IsLipschitzDomain E')
    (hb : Bornology.IsBounded Ω) :
    ∃ C : ℝ≥0, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F}
      {α M V : ℝ≥0}, ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, ‖u x‖ ≤ M) →
        HolderOnWith V α (iteratedFDeriv ℝ 2 u) Ω → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ x ∈ Ω,
          ‖fderiv ℝ u x‖ ≤ C * (M / ε + V * ε ^ (1 + (α : ℝ))) := by
  obtain ⟨C₂, hC₂⟩ := hΩ.exists_norm_iteratedFDeriv_two_le hb
  obtain ⟨c, hc0, hc1, hball⟩ :=
    hΩ.exists_closedBall_subset_inter_ball hb.isCompact_frontier one_pos
  obtain ⟨C₀, δ₀, hδ₀, hlip⟩ := hΩ.exists_dist_le_of_norm_fderiv_le hb
  set ρ : ℝ := min (δ₀ : ℝ) 1
  have hρ0 : 0 < ρ := lt_min hδ₀ one_pos
  refine ⟨⟨1 / (c * ρ) + 1 + C₂ * C₀, by positivity⟩,
    fun {F} _ _ u α M V hu hM hV ε hε hε1 x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hball x (subset_closure hx) (ρ * ε) (by positivity)
    (by nlinarith [min_le_right (δ₀ : ℝ) 1])
  have hyΩ : y ∈ Ω ∩ ball x (ρ * ε) := hy (mem_closedBall_self (by positivity))
  have hdxy : dist x y < ρ * ε := by simpa [dist_comm] using mem_ball.1 hyΩ.2
  -- The interior interpolation inequality at the centre `y`, on a ball of radius `c ρ ε`.
  have hy1 := HolderOnWith.norm_fderiv_le_of_contDiffOn hΩ.isOpen hu subset_rfl hV
    (fun z hz ↦ hM z hz) (by positivity) (hy.trans inter_subset_left)
  -- The Hessian bound at scale `ε` on all of `Ω`, and the mean value inequality along a chain.
  have hD2 : ∀ z ∈ Ω, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ C₂ * (M / ε ^ 2 + V * ε ^ (α : ℝ)) :=
    fun z hz ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hC₂ hu hM hV hε hε1 z hz
  have hmv := hlip (fun z hz ↦
      ((hu.contDiffAt (hΩ.isOpen.mem_nhds hz)).hasFDerivAt_fderiv le_rfl).differentiableAt)
    hD2 x hx y hyΩ.1 (hdxy.trans_le (by nlinarith [min_le_left (δ₀ : ℝ) 1]))
  -- Collect the three terms.
  have hcρ : c * ρ ≤ 1 := by nlinarith [min_le_right (δ₀ : ℝ) 1]
  have hpow : (c * (ρ * ε)) ^ (1 + (α : ℝ)) ≤ ε ^ (1 + (α : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hcρ hε.le])
      (by positivity)
  have hM1 : (M : ℝ) / (c * (ρ * ε)) = 1 / (c * ρ) * (M / ε) := by field_simp
  have hexp : (M / ε ^ 2 + V * ε ^ (α : ℝ)) * ε = M / ε + V * ε ^ (1 + (α : ℝ)) := by
    rw [Real.rpow_add hε, Real.rpow_one]
    field_simp
  have hle : dist x y ≤ ε := hdxy.le.trans (by nlinarith [min_le_right (δ₀ : ℝ) 1])
  have hxy : ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ C₂ * C₀ * (M / ε + V * ε ^ (1 + (α : ℝ))) := by
    rw [← dist_eq_norm, ← hexp]
    calc _ ≤ C₀ * (C₂ * (M / ε ^ 2 + V * ε ^ (α : ℝ))) * dist x y := hmv
      _ ≤ C₀ * (C₂ * (M / ε ^ 2 + V * ε ^ (α : ℝ))) * ε := by gcongr
      _ = _ := by ring
  calc ‖fderiv ℝ u x‖
      ≤ ‖fderiv ℝ u y‖ + ‖fderiv ℝ u x - fderiv ℝ u y‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ 1 / (c * ρ) * (M / ε) + V * ε ^ (1 + (α : ℝ)) +
          C₂ * C₀ * (M / ε + V * ε ^ (1 + (α : ℝ))) := by
        rw [← hM1]
        nlinarith [mul_le_mul_of_nonneg_left hpow V.coe_nonneg]
    _ ≤ (1 / (c * ρ) + 1 + C₂ * C₀) * (M / ε + V * ε ^ (1 + (α : ℝ))) := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (c * ρ))
          (by positivity : (0 : ℝ) ≤ V * ε ^ (1 + (α : ℝ))),
          (by positivity : (0 : ℝ) ≤ M / ε)]

end Set.IsLipschitzDomain

namespace Set.HasLipschitzGraphBoundary

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F]

/-- On a bounded set {lean}`Ω` with Lipschitz graph boundary in a real inner product space of
dimension $`n + 1`, and for $`\alpha \le 1`, there is a constant $`C`, depending only on {lean}`Ω`
and {lean}`α`, such that every $`\varphi` that is $`C^2` at each point of {lean}`Ω` with
$`\|\varphi\|`, $`\|D\varphi\|` and $`\|D^2\varphi\|` bounded by $`N` on {lean}`Ω` has $`\varphi`
and $`D\varphi` {lean}`α`-Hölder on {lean}`Ω` with constant $`C N`. Such a set is a Lipschitz domain
({name}`Set.HasLipschitzGraphBoundary.isLipschitzDomain`), so this is
{name}`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le` applied to $`\varphi` and
$`D\varphi`.
-/
theorem exists_holderOnWith_and_holderOnWith_fderiv_of_norm_le {n : ℕ}
    (hF : Module.finrank ℝ F = n + 1) {Ω : Set F} (hbdry : Ω.HasLipschitzGraphBoundary)
    (hΩ : Bornology.IsBounded Ω) (hα1 : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : F → G} {N : ℝ≥0},
      (∀ z ∈ Ω, ContDiffAt ℝ 2 φ z) → (∀ z ∈ Ω, ‖φ z‖ ≤ N) →
      (∀ z ∈ Ω, ‖fderiv ℝ φ z‖ ≤ N) → (∀ z ∈ Ω, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ N) →
      HolderOnWith (C * N) α φ Ω ∧ HolderOnWith (C * N) α (fderiv ℝ φ) Ω := by
  have hΩL := hbdry.isLipschitzDomain hF
  -- Two instances of the Hölder bound, as `φ` and `Dφ` take values in different universes.
  obtain ⟨C₀, hC₀⟩ := hΩL.exists_holderOnWith_of_norm_fderiv_le hΩ hα1
  obtain ⟨C₁, hC₁⟩ := hΩL.exists_holderOnWith_of_norm_fderiv_le hΩ hα1
  refine ⟨2 * (C₀ + C₁), fun {G} _ _ φ N hcd h0 h1 h2 => ?_⟩
  have hle (C : ℝ≥0) (hC : C ≤ C₀ + C₁) : C * (N + N) ≤ 2 * (C₀ + C₁) * N := by
    calc C * (N + N) ≤ (C₀ + C₁) * (N + N) := by gcongr
      _ = 2 * (C₀ + C₁) * N := by ring
  constructor
  · exact (hC₀ (fun z hz => (hcd z hz).differentiableAt (by norm_num)) h0 h1).mono_const
      (hle C₀ le_self_add)
  · refine (hC₁ (fun z hz => ((hcd z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)) h1 fun z hz => ?_).mono_const (hle C₁ le_add_self)
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h2 z hz

end Set.HasLipschitzGraphBoundary

namespace TauCeti

namespace CkHolderSpaceOn

variable {k : ℕ} {Ω : Opens E} {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a bounded Lipschitz domain and for $`\alpha \le 1`, there is a constant $`C`, depending only
on {lean}`Ω` and {lean}`α`, such that for every $`f \in C^{k,\alpha}(\Omega)` and every function
$`g` agreeing with $`f` on {lean}`Ω`, each iterated derivative of $`g` through order $`k` is
{lean}`α`-Hölder on {lean}`Ω` with constant $`C \|f\|`. Compare
{name}`TauCeti.CkHolderSpaceOn.holderOnWith_iteratedFDeriv_of_le`, with constant $`3 \|f\|`, on a
convex open set. -/
theorem exists_holderOnWith_iteratedFDeriv_of_isLipschitzDomain
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : Bornology.IsBounded (Ω : Set E))
    (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ {k : ℕ} {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : CkHolderSpaceOn k α Ω F) {g : E → F}, (∀ x : Ω, g x = f x) →
        ∀ {j : ℕ}, j ≤ k → HolderOnWith (C * ‖f‖₊) α (_root_.iteratedFDeriv ℝ j g) Ω := by
  obtain ⟨C, hC⟩ := hΩ.exists_holderOnWith_of_norm_fderiv_le hb hα
  refine ⟨2 * C + 1, fun {k F} _ _ f g hg j hj ↦ ?_⟩
  rcases hj.eq_or_lt with rfl | hj
  · -- The top derivative: the Hölder seminorm of the top field is at most `‖f‖`.
    refine (f.holderOnWith_iteratedFDeriv hg).mono_const ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [f.nnHolderNorm_iteratedFDeriv_le, mul_nonneg C.coe_nonneg (norm_nonneg f)]
  -- Below the top order: the field and the next one are bounded by `‖f‖`.
  have hcd := f.contDiffOn hg
  refine (hC (M := ‖f‖₊) (L := ‖f‖₊)
    (fun x hx ↦ (hcd.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast hj))
    (fun x hx ↦ f.norm_iteratedFDeriv_apply_le hg hj.le ⟨x, hx⟩)
    (fun x hx ↦ by
      rw [norm_fderiv_iteratedFDeriv]
      exact f.norm_iteratedFDeriv_apply_le hg hj ⟨x, hx⟩)).mono_const ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [norm_nonneg f]

/-- On a bounded Lipschitz domain, there is a constant $`C`, depending only on {lean}`Ω`, such that
for every $`f \in C^{k+1,\alpha}(\Omega)` and every function $`g` agreeing with $`f` on {lean}`Ω`,
$`g` is Lipschitz on {lean}`Ω` with constant $`C \|f\|`. -/
theorem exists_lipschitzOnWith_of_isLipschitzDomain (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ≥0, ∀ {k : ℕ} {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : CkHolderSpaceOn (k + 1) α Ω F) {g : E → F}, (∀ x : Ω, g x = f x) →
        LipschitzOnWith (C * ‖f‖₊) g Ω := by
  obtain ⟨C, hC⟩ := hΩ.exists_holderOnWith_of_norm_fderiv_le hb (α := 1) le_rfl
  refine ⟨2 * C, fun {k F} _ _ f g hg ↦ holderOnWith_one.1 ?_⟩
  have hcd := f.contDiffOn hg
  refine (hC (M := ‖f‖₊) (L := ‖f‖₊)
    (fun x hx ↦ (hcd.differentiableOn (by simp) x hx).differentiableAt (Ω.isOpen.mem_nhds hx))
    (fun x hx ↦ by simpa using f.norm_iteratedFDeriv_apply_le hg (i := 0) (by simp) ⟨x, hx⟩)
    (fun x hx ↦ by simpa using f.norm_iteratedFDeriv_apply_le hg (i := 1) (by simp) ⟨x, hx⟩)
    ).mono_const ?_
  exact le_of_eq (by ring)

/-- On a bounded Lipschitz domain and for $`\alpha \le 1`, there is a constant $`C`, depending only
on {lean}`Ω` and {lean}`α`, such that for every $`f \in C^{k+1,\alpha}(\Omega)` and every function
$`g` agreeing with $`f` on {lean}`Ω`, the derivative of $`g` is {lean}`α`-Hölder on {lean}`Ω` with
constant $`C \|f\|`. This is
{name}`TauCeti.CkHolderSpaceOn.exists_holderOnWith_iteratedFDeriv_of_isLipschitzDomain` at order
one, read through {name}`continuousMultilinearCurryFin1`. -/
theorem exists_holderOnWith_fderiv_of_isLipschitzDomain (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set E)) (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ {k : ℕ} {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : CkHolderSpaceOn (k + 1) α Ω F) {g : E → F}, (∀ x : Ω, g x = f x) →
        HolderOnWith (C * ‖f‖₊) α (fderiv ℝ g) Ω := by
  obtain ⟨C, hC⟩ := exists_holderOnWith_iteratedFDeriv_of_isLipschitzDomain hΩ hb hα
  refine ⟨C, fun {k F} _ _ f g hg ↦ ?_⟩
  have h := (continuousMultilinearCurryFin1 ℝ E F).lipschitzWith.comp_holderOnWith
    (hC f hg (j := 1) (by simp))
  rw [one_mul] at h
  convert h using 1
  ext x v
  simp

/-- On a bounded Lipschitz domain and for $`\alpha \le 1`, the inclusion
$`C^{k+1,\alpha}(\Omega) \to C^{k,\alpha}(\Omega)`, as a continuous linear map. Compare
{name}`TauCeti.CkHolderSpaceOn.inclusionSuccL`, on a convex open set, which has operator norm at
most $`3`. -/
def inclusionSuccLOfIsLipschitzDomain (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set E)) (hα : α ≤ 1) :
    CkHolderSpaceOn (k + 1) α Ω F →L[ℝ] CkHolderSpaceOn k α Ω F :=
  have hC := exists_holderOnWith_iteratedFDeriv_of_isLipschitzDomain hΩ hb hα
  inclusionSuccLOfHolderOnWith hC.choose fun f ↦ hC.choose_spec f f.extend_apply k.le_succ

/-- The inclusion $`C^{k+1,\alpha}(\Omega) \to C^{k,\alpha}(\Omega)` on a bounded Lipschitz domain
does not change values. -/
@[simp]
theorem inclusionSuccLOfIsLipschitzDomain_apply (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set E)) (hα : α ≤ 1) (f : CkHolderSpaceOn (k + 1) α Ω F)
    (x : Ω) : inclusionSuccLOfIsLipschitzDomain hΩ hb hα f x = f x :=
  inclusionSuccLOfHolderOnWith_apply _ _ f x

/-- The inclusion $`C^{k+1,\alpha}(\Omega) \to C^{k,\alpha}(\Omega)` on a bounded Lipschitz domain
keeps the derivative fields through order {lean}`k`. -/
@[simp]
theorem iteratedFDeriv_inclusionSuccLOfIsLipschitzDomain (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set E)) (hα : α ≤ 1) (f : CkHolderSpaceOn (k + 1) α Ω F)
    (i : Fin (k + 1)) (x : Ω) :
    (inclusionSuccLOfIsLipschitzDomain hΩ hb hα f).iteratedFDeriv i x =
      f.iteratedFDeriv i.castSucc x :=
  iteratedFDeriv_inclusionSuccLOfHolderOnWith _ _ f i x

end CkHolderSpaceOn

end TauCeti

namespace ContinuousLinearMap

open TauCeti

variable {k : ℕ} {Ω : Opens E} {F₁ : Type*} {F₂ : Type*} {F₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- On a bounded Lipschitz domain and for $`\alpha \le 1`, pointwise application of a continuous
bilinear map to $`C^{k,\alpha}` functions on {lean}`Ω`. Fixing the first argument gives bounded
multiplication by a coefficient field in $`C^{k,\alpha}(\Omega)`. Compare
{name}`ContinuousLinearMap.compCkHolderOn₂`, on a convex open set. -/
def compCkHolderOn₂OfIsLipschitzDomain (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : Bornology.IsBounded (Ω : Set E)) (hα : α ≤ 1) :
    CkHolderSpaceOn k α Ω F₁ →L[ℝ] CkHolderSpaceOn k α Ω F₂ →L[ℝ] CkHolderSpaceOn k α Ω F₃ :=
  have hC := CkHolderSpaceOn.exists_holderOnWith_iteratedFDeriv_of_isLipschitzDomain hΩ hb hα
  have hD := CkHolderSpaceOn.exists_holderOnWith_iteratedFDeriv_of_isLipschitzDomain hΩ hb hα
  B.compCkHolderOn₂OfHolderOnWith hC.choose hD.choose
    (fun f _ hj ↦ hC.choose_spec f f.extend_apply hj)
    (fun g _ hj ↦ hD.choose_spec g g.extend_apply hj)

/-- The lifted bilinear operation on $`C^{k,\alpha}(\Omega)` of a bounded Lipschitz domain is
pointwise the original one. -/
@[simp]
theorem compCkHolderOn₂OfIsLipschitzDomain_apply (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : Bornology.IsBounded (Ω : Set E)) (hα : α ≤ 1)
    (f : CkHolderSpaceOn k α Ω F₁) (g : CkHolderSpaceOn k α Ω F₂) (x : Ω) :
    B.compCkHolderOn₂OfIsLipschitzDomain hΩ hb hα f g x = B (f x) (g x) :=
  compCkHolderOn₂OfHolderOnWith_apply _ _ _ _ _ f g x

/-- On a bounded Lipschitz domain and for $`\alpha \le 1`, the lifted bilinear map on
$`C^{k,\alpha}(\Omega)` has operator norm at most $`C \|B\|`, for a constant $`C` independent of
$`B`. -/
theorem exists_norm_compCkHolderOn₂OfIsLipschitzDomain_le
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : Bornology.IsBounded (Ω : Set E)) (hα : α ≤ 1) :
    ∃ C : ℝ, ∀ B : F₁ →L[ℝ] F₂ →L[ℝ] F₃,
      ‖B.compCkHolderOn₂OfIsLipschitzDomain (k := k) hΩ hb hα‖ ≤ C * ‖B‖ :=
  ⟨_, fun B ↦ norm_compCkHolderOn₂OfHolderOnWith_le B _ _ _ _⟩

/-- *The order-{lean}`k` Leibniz estimate* in $`C^{k,\alpha}(\Omega)` on a bounded Lipschitz domain,
for $`\alpha \le 1`:
$`\|B(f, g)\|_{C^{k,\alpha}(\Omega)} \le C \|B\| \|f\|_{C^{k,\alpha}(\Omega)} \|g\|_{C^{k,\alpha}(\Omega)}`
for a constant $`C` independent of $`B`, $`f` and $`g`. Compare
{name}`ContinuousLinearMap.norm_compCkHolderOn₂_apply_le`, with the explicit constant
$`(k + 7) 2^k`, on a convex open set. -/
theorem exists_norm_compCkHolderOn₂OfIsLipschitzDomain_apply_le
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : Bornology.IsBounded (Ω : Set E)) (hα : α ≤ 1) :
    ∃ C : ℝ, ∀ (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (f : CkHolderSpaceOn k α Ω F₁)
      (g : CkHolderSpaceOn k α Ω F₂),
      ‖B.compCkHolderOn₂OfIsLipschitzDomain hΩ hb hα f g‖ ≤ C * ‖B‖ * ‖f‖ * ‖g‖ := by
  obtain ⟨C, hC⟩ := exists_norm_compCkHolderOn₂OfIsLipschitzDomain_le (k := k) (F₁ := F₁)
    (F₂ := F₂) (F₃ := F₃) hΩ hb hα
  exact ⟨C, fun B f g ↦ ((B.compCkHolderOn₂OfIsLipschitzDomain hΩ hb hα).le_opNorm₂ f g).trans
    (by gcongr; exact hC B)⟩

end ContinuousLinearMap
