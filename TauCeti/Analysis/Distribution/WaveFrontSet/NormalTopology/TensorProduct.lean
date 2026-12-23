/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology
public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.Transport
public import TauCeti.Analysis.Distribution.WaveFrontSet.TensorProduct
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Convex.Cone.InfDist
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.TestFunction.Compact
import TauCeti.Analysis.Distribution.TestFunction.FourierSeries
import TauCeti.Analysis.Distribution.TestFunction.Frechet
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Analysis.LocallyConvex.Bounded
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.LocallyConvex.DominatedSeries
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.Analysis.Normed.Module.Seminorm.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Topology.Sets.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the tensor product in the normal topology

Let $`\Omega \subseteq E` and $`O \subseteq D` be open sets of finite-dimensional real inner product
spaces, and $`\Gamma_1`, $`\Gamma_2` cones of nonzero covectors over $`\Omega` and $`O`, closed in
$`\Omega \times (E \setminus \{0\})` and $`O \times (D \setminus \{0\})`. The tensor product
$`S \otimes T` of distributions ({name}`Distribution.tensorProduct`), moved to an open set $`W` of
the Euclidean product {forward_lean}`WithLp 2 (E × D)` by {name}`Distribution.transportCLM`, has its
wave front set in the fixed cone $`\Gamma_1 \boxtimes \Gamma_2` ({name}`TauCeti.tensorCone`) of the
nonzero covectors $`((x, y), (\xi, \eta))` with $`\xi = 0` or $`(x, \xi) \in \Gamma_1`, and
$`\eta = 0` or $`(y, \eta) \in \Gamma_2`, whenever $`\operatorname{WF}(S) \subseteq \Gamma_1` and
$`\operatorname{WF}(T) \subseteq \Gamma_2`
({name}`Distribution.waveFrontSet_transportCLM_tensorProduct_subset_tensorCone`).

This file proves that for a fixed $`v \in \mathcal{D}'_{\Gamma_2}(O)` the map
$`u \mapsto u \otimes v` is continuous for the normal topologies of Hörmander's spaces
({forward}`TauCeti.WaveFrontSpace.tensorProductRightCLM`):

$`\cdot \otimes v`, a continuous $`\mathbb{C}`-linear map from $`\mathcal{D}'_{\Gamma_1}(\Omega)` to
$`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(W)`.

This is the continuity of the tensor product in its first variable. Continuity in the second
variable follows by swapping the factors ({forward}`TauCeti.WaveFrontSpace.tensorProductLeftCLM`):
the swap the real linear isometric equivalence from {forward_lean}`WithLp 2 (E × D)` to
{forward_lean}`WithLp 2 (D × E)` carries $`v \otimes u` to $`u \otimes v`
({name}`Distribution.transportCLM_withLpProdComm_transportCLM_tensorProduct`) and
$`\Gamma_2 \boxtimes \Gamma_1` to $`\Gamma_1 \boxtimes \Gamma_2`, and transport along it is
continuous for the normal topologies ({name}`TauCeti.WaveFrontSpace.transportCLM`). So the tensor
product is separately continuous.

The tensor product is moreover *hypocontinuous*: the estimates are uniform when the fixed factor
ranges over a bounded set. In the language of Mathlib, the maps $`u \mapsto (v \mapsto u \otimes v)`
({forward}`TauCeti.WaveFrontSpace.continuous_tensorProductLeftCLM`) and
$`v \mapsto (u \mapsto u \otimes v)`
({forward}`TauCeti.WaveFrontSpace.continuous_tensorProductRightCLM`) are continuous into the spaces
of continuous linear maps with the topology of uniform convergence on bounded sets: as one factor
tends to $`0`, $`u \otimes v` tends to $`0` uniformly for the other factor in a bounded set. The
tensor product is not jointly continuous in general, so this is the form of continuity in both
variables that holds.

## The estimates

Continuity into $`\mathcal{D}'(W)` holds because $`(u \otimes v) \psi` is the value of $`u` at the
partial pairing of $`v` with $`\psi`, which depends continuously on $`\psi`. For a seminorm
$`\|\cdot\|_{\varphi,\Lambda,N}` of the target, a partition of unity cuts $`\varphi` into pieces
supported near single points $`p_0 = (x_0, y_0)` of its support. Near $`p_0` there are closed cones
$`A_1` and $`A_2` of directions avoiding $`\Gamma_1` and $`\Gamma_2`, and a product cutoff
$`\chi (x, y) = \chi_1 x \chi_2 y` equal to one near $`p_0`, such that every covector $`n` lies in
one of three regions ({forward}`TauCeti.exists_cone_data`):

* $`\operatorname{fst}(n) \in A_1` and $`c \|\operatorname{snd}(n)\| \le \|\operatorname{fst}(n)\|`,
  where $`u` decays in the direction $`\operatorname{fst}(n)` over the support of $`\chi_1`;
* $`\operatorname{snd}(n) \in A_2` and $`c \|\operatorname{fst}(n)\| \le \|\operatorname{snd}(n)\|`,
  where $`v` decays in the direction $`\operatorname{snd}(n)` over the support of $`\chi_2`;
* or $`n` is close to a direction of $`\Gamma_1 \boxtimes \Gamma_2` at $`p_0`, hence far from
  $`\Lambda`: $`\kappa (\|\zeta\| + \|n\|) \le \|\zeta - n\|` for $`\zeta \in \Lambda`.

The localized Fourier transform of $`u \otimes v` with a cutoff $`\varphi` supported near $`p_0` is
the lattice series ({name}`Distribution.hasSum_fourier_add_mul_localFourier`)

$`(u \otimes v)(\varphi e_{\zeta}) = \sum_m \operatorname{covolume}(L)^{-1} \mathcal{F}\varphi(\zeta + m)\, u(\chi_1 e_{-\operatorname{fst}(m)})\, v(\chi_2 e_{-\operatorname{snd}(m)})`.

In each region one factor decays rapidly, so the terms decay jointly in $`\zeta \in \Lambda` and
$`m` ({forward}`TauCeti.exists_bound_of_offRegions`), except for the factor
$`u(\chi_1 e_{-\operatorname{fst}(m)})`, which only the continuous seminorm $`\|u\|_{\chi_1,A_1,K}`
of $`\mathcal{D}'_{\Gamma_1}(\Omega)` controls, for $`-\operatorname{fst}(m) \in A_1`. The terms
with $`-\operatorname{fst}(m) \notin A_1` are the pairing of $`u` with a single test function, the
Fourier series of the modulated cutoffs $`\chi_1 e_{\operatorname{fst}(m)}` with the remaining
coefficients. Weighted by $`(1 + \|\zeta\|)^N`, these test functions form a bounded set of smooth
functions supported in $`\operatorname{tsupport}(\chi_1)`, on which $`u` is bounded by a continuous
seminorm of $`\mathcal{D}'(\Omega)`, since bounded sets of such functions are relatively compact.
The argument follows that of
{name (scope := "TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.Pullback")}`TauCeti.WaveFrontSpace.pullbackInlCLM`.

The constants depend on $`v` only through a polynomial bound for $`v(\chi_2 e_{\eta})`, the decay of
$`v(\chi_2 e_{\eta})` on $`A_2`, and, for the values $`(u \otimes v) \psi` on a compact set of test
functions, a finite-order bound for $`v` on a compact set. On a bounded set of
$`\mathcal{D}'_{\Gamma_2}(O)` the decay is bounded by the seminorm $`\|v\|_{\chi_2,A_2,M}`, and the
other two bounds are uniform by the Banach–Steinhaus theorem
({name}`Distribution.exists_forall_norm_localFourier_le_of_bddAbove`,
{name}`Distribution.exists_forall_norm_apply_le_of_bddAbove`), which gives the hypocontinuity
through {name}`TauCeti.WaveFrontSpace.continuous_of_forall_isVonNBounded_le`.

## Main declarations

* {forward}`TauCeti.WaveFrontSpace.tensorProductRightCLM`: the tensor product $`\cdot \otimes v`, a
  continuous $`\mathbb{C}`-linear map from $`\mathcal{D}'_{\Gamma_1}(\Omega)` to
  $`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(W)` with a fixed $`v \in \mathcal{D}'_{\Gamma_2}(O)`.
* {forward}`TauCeti.WaveFrontSpace.toDistribution_tensorProductRightCLM`: it is
  {name}`Distribution.tensorProduct`, transported to $`W`.
* {forward}`TauCeti.WaveFrontSpace.tensorProductLeftCLM`: the tensor product $`u \otimes \cdot`, a
  continuous $`\mathbb{C}`-linear map from $`\mathcal{D}'_{\Gamma_2}(O)` to
  $`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(W)` with a fixed
  $`u \in \mathcal{D}'_{\Gamma_1}(\Omega)`, with
  {forward}`TauCeti.WaveFrontSpace.toDistribution_tensorProductLeftCLM` and
  {forward}`TauCeti.WaveFrontSpace.tensorProductLeftCLM_apply`.
* {forward}`TauCeti.WaveFrontSpace.continuous_tensorProductLeftCLM`,
  {forward}`TauCeti.WaveFrontSpace.continuous_tensorProductRightCLM`: hypocontinuity of the tensor
  product.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorem 8.2.9 (the wave front set of a tensor product).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §4, Theorem 4.6 (the tensor product in the normal topology, and its
  hypocontinuity).
-/

public section

noncomputable section

open Complex Filter Function Metric Set TopologicalSpace TestFunction WithLp
open scoped Distributions Topology FourierTransform ContDiff Real RealInnerProductSpace Pointwise

namespace TauCeti

open Distribution

section Separation

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D]
  [NormedSpace ℝ D]

omit [NormedSpace ℝ E] [NormedSpace ℝ D] in
/-- The sum of the distances of the two components of {lean}`ζ` to {lean}`Z₁` and {lean}`Z₂`. -/
private def dirDist (Z₁ : Set E) (Z₂ : Set D) (ζ : WithLp 2 (E × D)) : ℝ :=
  infDist ζ.fst Z₁ + infDist ζ.snd Z₂

omit [NormedSpace ℝ E] [NormedSpace ℝ D] in
private theorem continuous_dirDist (Z₁ : Set E) (Z₂ : Set D) : Continuous (dirDist Z₁ Z₂) :=
  ((continuous_infDist_pt Z₁).comp (by fun_prop)).add
    ((continuous_infDist_pt Z₂).comp (by fun_prop))

private theorem dirDist_smul {Z₁ : Set E} {Z₂ : Set D}
    (hZ₁ : ∀ t : ℝ, 0 < t → ∀ z ∈ Z₁, t • z ∈ Z₁) (hZ₂ : ∀ t : ℝ, 0 < t → ∀ z ∈ Z₂, t • z ∈ Z₂)
    {t : ℝ} (ht : 0 < t) (ζ : WithLp 2 (E × D)) : dirDist Z₁ Z₂ (t • ζ) = t * dirDist Z₁ Z₂ ζ := by
  simp only [dirDist, WithLp.smul_fst, WithLp.smul_snd, infDist_smul_of_smul_mem hZ₁ ht,
    infDist_smul_of_smul_mem hZ₂ ht]
  ring

omit [NormedSpace ℝ E] [NormedSpace ℝ D] in
/-- {name}`dirDist` is $`2`-Lipschitz. -/
private theorem dirDist_le_add (Z₁ : Set E) (Z₂ : Set D) (ζ n : WithLp 2 (E × D)) :
    dirDist Z₁ Z₂ ζ ≤ dirDist Z₁ Z₂ n + 2 * ‖ζ - n‖ := by
  have h₁ := infDist_le_infDist_add_dist (x := ζ.fst) (y := n.fst) (s := Z₁)
  have h₂ := infDist_le_infDist_add_dist (x := ζ.snd) (y := n.snd) (s := Z₂)
  have h₃ : dist ζ.fst n.fst ≤ ‖ζ - n‖ := by
    simpa only [dist_eq_norm, WithLp.sub_fst] using WithLp.norm_fst_le (x := ζ - n)
  have h₄ : dist ζ.snd n.snd ≤ ‖ζ - n‖ := by
    simpa only [dist_eq_norm, WithLp.sub_snd] using WithLp.norm_snd_le (x := ζ - n)
  simp only [dirDist]
  linarith

/-- On a closed cone {lean}`V` none of whose nonzero directions has both components in the closed
cones {lean}`Z₁` and {lean}`Z₂`, {lean}`dirDist Z₁ Z₂` is bounded below by a positive multiple of
the norm. -/
private theorem exists_mul_norm_le_dirDist [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    {Z₁ : Set E} {Z₂ : Set D} (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) (hZ₁0 : (0 : E) ∈ Z₁)
    (hZ₂0 : (0 : D) ∈ Z₂) (hZ₁c : ∀ t : ℝ, 0 < t → ∀ z ∈ Z₁, t • z ∈ Z₁)
    (hZ₂c : ∀ t : ℝ, 0 < t → ∀ z ∈ Z₂, t • z ∈ Z₂) {V : Set (WithLp 2 (E × D))} (hV : IsClosed V)
    (hVcone : ∀ t : ℝ, 0 < t → ∀ ζ ∈ V, t • ζ ∈ V)
    (hVZ : ∀ ζ ∈ V, ζ ≠ 0 → ζ.fst ∈ Z₁ → ζ.snd ∉ Z₂) :
    ∃ β > 0, β ≤ 1 ∧ ∀ ζ ∈ V, β * ‖ζ‖ ≤ dirDist Z₁ Z₂ ζ := by
  set K := V ∩ sphere (0 : WithLp 2 (E × D)) 1
  have hK : IsCompact K := (isCompact_sphere 0 1).inter_left hV
  -- The bound on the unit sphere gives the bound everywhere, by homogeneity.
  have hscale {β : ℝ} (hβ : ∀ u ∈ K, β ≤ dirDist Z₁ Z₂ u) (ζ : WithLp 2 (E × D)) (hζ : ζ ∈ V) :
      β * ‖ζ‖ ≤ dirDist Z₁ Z₂ ζ := by
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · simp only [norm_zero, mul_zero, dirDist]
      exact add_nonneg infDist_nonneg infDist_nonneg
    have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have hu : ‖ζ‖⁻¹ • ζ ∈ K := ⟨hVcone _ (inv_pos.2 hn) ζ hζ, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
    have h := hβ _ hu
    rw [dirDist_smul hZ₁c hZ₂c (inv_pos.2 hn), le_inv_mul_iff₀ hn] at h
    linarith
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · exact ⟨1, one_pos, le_rfl, hscale (by simp [hK0])⟩
  obtain ⟨u₀, hu₀, hmin⟩ := hK.exists_isMinOn hKne (continuous_dirDist Z₁ Z₂).continuousOn
  -- The minimum is positive: otherwise both components of `u₀` would lie in the cones.
  have hpos : 0 < dirDist Z₁ Z₂ u₀ := by
    have h₁ := infDist_nonneg (x := u₀.fst) (s := Z₁)
    have h₂ := infDist_nonneg (x := u₀.snd) (s := Z₂)
    by_contra hle
    have h₁' : infDist u₀.fst Z₁ = 0 := by simp only [dirDist] at hle; linarith
    have h₂' : infDist u₀.snd Z₂ = 0 := by simp only [dirDist] at hle; linarith
    have hu₀0 : u₀ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u₀, hu₀.2⟩
    exact hVZ u₀ hu₀.1 hu₀0 ((hZ₁.mem_iff_infDist_zero ⟨0, hZ₁0⟩).2 h₁')
      ((hZ₂.mem_iff_infDist_zero ⟨0, hZ₂0⟩).2 h₂')
  exact ⟨min (dirDist Z₁ Z₂ u₀) 1, lt_min hpos one_pos, min_le_right _ _,
    hscale fun u hu ↦ (min_le_left _ _).trans (hmin hu)⟩

/-- The covectors {lean}`n` lying in neither of the two regions
$`R_1 = \{\operatorname{fst}(n) \in A_1,\ c \|\operatorname{snd}(n)\| \le \|\operatorname{fst}(n)\|\}`
and
$`R_2 = \{\operatorname{snd}(n) \in A_2,\ c \|\operatorname{fst}(n)\| \le \|\operatorname{snd}(n)\|\}`.
-/
private def offRegions (A₁ : Set E) (A₂ : Set D) (c : ℝ) (n : WithLp 2 (E × D)) : Prop :=
  ¬(n.fst ∈ A₁ ∧ c * ‖n.snd‖ ≤ ‖n.fst‖) ∧ ¬(n.snd ∈ A₂ ∧ c * ‖n.fst‖ ≤ ‖n.snd‖)

omit [NormedSpace ℝ E] in
/-- Off the region $`\{a \in A,\ c s \le \|a\|\}`, a vector {lean}`a` with $`\|a\| \le r` and
$`s \le r` is within {lean}`c * r` of {lean}`Z`, when the complement of {lean}`A` is within
$`c \|\cdot\|` of {lean}`Z` and $`0 \in Z`. It is applied to either component {lean}`a` of a
covector $`n`, with {lean}`s` the norm of the other component and $`r = \|n\|`. -/
private theorem infDist_le_mul_of_not_and {Z A : Set E} (hZ0 : (0 : E) ∈ Z) {c : ℝ}
    (hA : ∀ a ∉ A, infDist a Z < c * ‖a‖) (hc : 0 ≤ c) {a : E} {r s : ℝ} (har : ‖a‖ ≤ r)
    (hsr : s ≤ r) (ha : ¬(a ∈ A ∧ c * s ≤ ‖a‖)) : infDist a Z ≤ c * r := by
  have h0 : infDist a Z ≤ ‖a‖ := by simpa using infDist_le_dist_of_mem (x := a) hZ0
  rcases not_and_or.1 ha with hA' | hlt
  · exact (hA _ hA').le.trans (mul_le_mul_of_nonneg_left har hc)
  · push Not at hlt
    nlinarith

omit [NormedSpace ℝ E] [NormedSpace ℝ D] in
/-- *Separation from the cone $`V`.* If {lean}`β * ‖ζ‖ ≤ dirDist Z₁ Z₂ ζ` on $`V`, with
$`\beta \le 1`, and the complements of {lean}`A₁` and {lean}`A₂` are within $`(\beta / 4) \|\cdot\|`
of {lean}`Z₁` and {lean}`Z₂`, then every covector {lean}`n` off the two regions $`R_1` and $`R_2` is
far from $`V`: $`\beta / (12 + \beta) (\|\zeta\| + \|n\|) \le \|\zeta - n\|` for $`\zeta \in V`. -/
private theorem mul_add_le_norm_sub_of_offRegions {Z₁ A₁ : Set E} {Z₂ A₂ : Set D}
    (hZ₁0 : (0 : E) ∈ Z₁) (hZ₂0 : (0 : D) ∈ Z₂) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hA₁ : ∀ a ∉ A₁, infDist a Z₁ < β / 4 * ‖a‖) (hA₂ : ∀ a ∉ A₂, infDist a Z₂ < β / 4 * ‖a‖)
    {ζ : WithLp 2 (E × D)} (hζ : β * ‖ζ‖ ≤ dirDist Z₁ Z₂ ζ) {n : WithLp 2 (E × D)}
    (hn : offRegions A₁ A₂ (β / 4) n) : β / (12 + β) * (‖ζ‖ + ‖n‖) ≤ ‖ζ - n‖ := by
  have h₁ := infDist_le_mul_of_not_and hZ₁0 hA₁ (by positivity) (WithLp.norm_fst_le (x := n))
    (WithLp.norm_snd_le (x := n)) hn.1
  have h₂ := infDist_le_mul_of_not_and hZ₂0 hA₂ (by positivity) (WithLp.norm_snd_le (x := n))
    (WithLp.norm_fst_le (x := n)) hn.2
  have hL := dirDist_le_add Z₁ Z₂ ζ n
  have htri : ‖n‖ ≤ ‖ζ‖ + ‖ζ - n‖ := by
    simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' n ζ
  have hd := norm_nonneg (ζ - n)
  simp only [dirDist] at hL hζ
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end Separation

section ConeData

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]

/-- *Cones adapted to a seminorm of the tensor product.* Let {lean}`V` be a closed cone of covectors
of $`E \times D` none of whose directions at {lean}`p₀` lies in $`\Gamma_1 \boxtimes \Gamma_2`. Then
there are neighbourhoods $`U_1` of {lean}`p₀.fst` and $`U_2` of {lean}`p₀.snd`, closed cones $`A_1`
and $`A_2` of directions avoiding {lean}`Γ₁` over $`U_1` and {lean}`Γ₂` over $`U_2`, and constants
$`c, \kappa > 0` such that every covector $`n` lying in neither of the regions
$`\{\operatorname{fst}(n) \in A_1,\ c \|\operatorname{snd}(n)\| \le \|\operatorname{fst}(n)\|\}` and
$`\{\operatorname{snd}(n) \in A_2,\ c \|\operatorname{fst}(n)\| \le \|\operatorname{snd}(n)\|\}` is
far from {lean}`V`: $`\kappa (\|\zeta\| + \|n\|) \le \|\zeta - n\|` for $`\zeta \in V`. -/
private theorem exists_cone_data {Ω : Set E} {O : Set D} {Γ₁ : Set (E × E)} {Γ₂ : Set (D × D)}
    (hΓ₁ : IsOpen ((Ω ×ˢ {0}ᶜ) \ Γ₁)) (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁)
    (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0) (hΓ₂ : IsOpen ((O ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    {p₀ : WithLp 2 (E × D)} (hp₀ : p₀.fst ∈ Ω ∧ p₀.snd ∈ O) {V : Set (WithLp 2 (E × D))}
    (hV : IsClosed V) (hVcone : ∀ t : ℝ, 0 < t → ∀ ζ ∈ V, t • ζ ∈ V)
    (hVΓ : ∀ ζ ∈ V, (p₀, ζ) ∉ tensorCone Γ₁ Γ₂) :
    ∃ U₁ ∈ 𝓝 p₀.fst, ∃ U₂ ∈ 𝓝 p₀.snd, ∃ (A₁ : Set E) (A₂ : Set D), IsClosed A₁ ∧
      (∀ t : ℝ, 0 < t → ∀ a ∈ A₁, t • a ∈ A₁) ∧ IsClosed A₂ ∧
      (∀ t : ℝ, 0 < t → ∀ a ∈ A₂, t • a ∈ A₂) ∧ Disjoint (U₁ ×ˢ A₁) Γ₁ ∧
      Disjoint (U₂ ×ˢ A₂) Γ₂ ∧ ∃ c > 0, ∃ κ > 0, κ ≤ 1 ∧ ∀ ζ ∈ V, ∀ n,
        offRegions A₁ A₂ c n → κ * (‖ζ‖ + ‖n‖) ≤ ‖ζ - n‖ := by
  set Z₁ : Set E := insert 0 {ξ | (p₀.fst, ξ) ∈ Γ₁}
  set Z₂ : Set D := insert 0 {η | (p₀.snd, η) ∈ Γ₂}
  have hZ₁ : IsClosed Z₁ := hΓ₁.isClosed_insert_zero_setOf_mem hp₀.1
  have hZ₂ : IsClosed Z₂ := hΓ₂.isClosed_insert_zero_setOf_mem hp₀.2
  have hZ₁c : ∀ t : ℝ, 0 < t → ∀ z ∈ Z₁, t • z ∈ Z₁ :=
    forall_smul_mem_insert_zero fun t ht _ hξ ↦ hcone₁ _ hξ t ht
  have hZ₂c : ∀ t : ℝ, 0 < t → ∀ z ∈ Z₂, t • z ∈ Z₂ :=
    forall_smul_mem_insert_zero fun t ht _ hη ↦ hcone₂ _ hη t ht
  have hZ₁0 : (0 : E) ∈ Z₁ := mem_insert _ _
  have hZ₂0 : (0 : D) ∈ Z₂ := mem_insert _ _
  obtain ⟨β, hβ, hβ1, hβV⟩ := exists_mul_norm_le_dirDist hZ₁ hZ₂ hZ₁0 hZ₂0 hZ₁c hZ₂c hV hVcone
    fun ζ hζ hζ0 h₁ h₂ ↦ hVΓ ζ hζ (mem_tensorCone.2 ⟨hζ0, h₁, h₂⟩)
  -- The cones `A₁ = {a | (β / 4) ‖a‖ ≤ dist (a, Z₁)}` and `A₂` avoid `Γ₁` and `Γ₂` nearby.
  obtain ⟨U₁, hU₁, A₁, hA₁, hA₁c, hU₁Γ, hA₁Z⟩ :=
    hΓ₁.exists_mem_nhds_cone_disjoint_prod_infDist_lt hcone₁ hΓ₁0 hp₀.1 (by positivity : 0 < β / 4)
  obtain ⟨U₂, hU₂, A₂, hA₂, hA₂c, hU₂Γ, hA₂Z⟩ :=
    hΓ₂.exists_mem_nhds_cone_disjoint_prod_infDist_lt hcone₂ hΓ₂0 hp₀.2 (by positivity : 0 < β / 4)
  exact ⟨U₁, hU₁, U₂, hU₂, A₁, A₂, hA₁, hA₁c, hA₂, hA₂c, hU₁Γ, hU₂Γ, β / 4, by positivity,
    β / (12 + β), by positivity, by rw [div_le_one (by positivity)]; linarith,
    fun ζ hζ n hn ↦ mul_add_le_norm_sub_of_offRegions hZ₁0 hZ₂0 hβ hβ1 hA₁Z hA₂Z (hβV ζ hζ) hn⟩

end ConeData

/-! ### Decay of the terms of the lattice series -/

section Decay

variable {E D : Type*} [NormedAddCommGroup E] [NormedAddCommGroup D]

/-- $`1 + \|\zeta\| \le (1 + \|\zeta - n\|) (1 + \|n\|)`. -/
private theorem one_add_norm_le_mul_sub (ζ n : WithLp 2 (E × D)) :
    1 + ‖ζ‖ ≤ (1 + ‖ζ - n‖) * (1 + ‖n‖) := by
  simpa using one_add_norm_add_le (ζ - n) n

/-- If $`r \le a + b` and $`c b \le a`, then $`1 + r \le (1 + c^{-1}) (1 + a)`. It is applied with
$`r = \|n\|` and {lean}`a`, {lean}`b` the norms of the two components of a covector $`n`, on the
region where the component of norm {lean}`a` dominates. -/
private theorem one_add_le_of_le_add_of_mul_le {c : ℝ} (hc : 0 < c) {r a b : ℝ} (hr : r ≤ a + b)
    (hb : c * b ≤ a) : 1 + r ≤ (1 + c⁻¹) * (1 + a) := by
  have h' : b ≤ c⁻¹ * a := by rwa [le_inv_mul_iff₀ hc]
  have he : (1 + c⁻¹) * (1 + a) = 1 + a + c⁻¹ * a + c⁻¹ := by ring
  have : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  linarith [he]

variable {f : WithLp 2 (E × D) → ℂ} {g : D → ℂ} {ζ n : WithLp 2 (E × D)} {N P k : ℕ}

/-- *The region $`c \|\operatorname{snd}(n)\| \le \|\operatorname{fst}(n)\|`.* There $`1 + \|n\|` is
comparable to {lean}`1 + ‖n.fst‖`, so the polynomial growth of {lean}`g` and the shift of the weight
of {lean}`ζ` cost a power of {lean}`1 + ‖n.fst‖`. -/
private theorem bound_of_mul_norm_snd_le {c : ℝ} (hc : 0 < c) (hn : c * ‖n.snd‖ ≤ ‖n.fst‖)
    {B Cg : ℝ} (hB : (1 + ‖ζ - n‖) ^ N * ‖f (ζ - n)‖ ≤ B) (hCg : 0 ≤ Cg)
    (hg : ‖g n.snd‖ ≤ Cg * (1 + ‖n.snd‖) ^ k) :
    (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * ‖f (ζ - n) * g n.snd‖) ≤
      B * Cg * (1 + c⁻¹) ^ (N + P + k) * (1 + ‖n.fst‖) ^ (N + P + k) := by
  have hpe := one_add_norm_le_mul_sub ζ n
  have hnn := one_add_le_of_le_add_of_mul_le hc (WithLp.prod_norm_le_norm_fst_add_norm_snd n) hn
  have hsnd : 1 + ‖n.snd‖ ≤ 1 + ‖n‖ := by gcongr; exact WithLp.norm_snd_le (x := n)
  have hB0 : 0 ≤ B := (by positivity : (0 : ℝ) ≤ (1 + ‖ζ - n‖) ^ N * ‖f (ζ - n)‖).trans hB
  rw [norm_mul]
  calc (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * (‖f (ζ - n)‖ * ‖g n.snd‖))
      ≤ ((1 + ‖ζ - n‖) * (1 + ‖n‖)) ^ N *
          ((1 + ‖n‖) ^ P * (‖f (ζ - n)‖ * (Cg * (1 + ‖n‖) ^ k))) := by
        gcongr
        exact hg.trans (by gcongr)
    _ = ((1 + ‖ζ - n‖) ^ N * ‖f (ζ - n)‖) * Cg * (1 + ‖n‖) ^ (N + P + k) := by
        rw [mul_pow]; ring
    _ ≤ B * Cg * ((1 + c⁻¹) * (1 + ‖n.fst‖)) ^ (N + P + k) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- *The region $`c \|\operatorname{fst}(n)\| \le \|\operatorname{snd}(n)\|`.* There $`1 + \|n\|` is
comparable to {lean}`1 + ‖n.snd‖`, and the decay of {lean}`g` absorbs the weights. -/
private theorem bound_of_mul_norm_fst_le {c : ℝ} (hc : 0 < c) (hn : c * ‖n.fst‖ ≤ ‖n.snd‖)
    {B Dg : ℝ} (hB : (1 + ‖ζ - n‖) ^ N * ‖f (ζ - n)‖ ≤ B)
    (hD : (1 + ‖n.snd‖) ^ (N + P) * ‖g n.snd‖ ≤ Dg) :
    (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * ‖f (ζ - n) * g n.snd‖) ≤ B * (1 + c⁻¹) ^ (N + P) * Dg := by
  have hpe := one_add_norm_le_mul_sub ζ n
  have hnn := one_add_le_of_le_add_of_mul_le hc
    ((WithLp.prod_norm_le_norm_fst_add_norm_snd n).trans_eq (add_comm _ _)) hn
  have hB0 : 0 ≤ B := (by positivity : (0 : ℝ) ≤ (1 + ‖ζ - n‖) ^ N * ‖f (ζ - n)‖).trans hB
  rw [norm_mul]
  calc (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * (‖f (ζ - n)‖ * ‖g n.snd‖))
      ≤ ((1 + ‖ζ - n‖) * (1 + ‖n‖)) ^ N * ((1 + ‖n‖) ^ P * (‖f (ζ - n)‖ * ‖g n.snd‖)) := by
        gcongr
    _ = ((1 + ‖ζ - n‖) ^ N * ‖f (ζ - n)‖) * ((1 + ‖n‖) ^ (N + P) * ‖g n.snd‖) := by
        rw [mul_pow]; ring
    _ ≤ B * (((1 + c⁻¹) * (1 + ‖n.snd‖)) ^ (N + P) * ‖g n.snd‖) := by gcongr
    _ = B * (1 + c⁻¹) ^ (N + P) * ((1 + ‖n.snd‖) ^ (N + P) * ‖g n.snd‖) := by
        rw [mul_pow]; ring
    _ ≤ _ := by gcongr

/-- *Off the two regions.* There $`\|\zeta - n\|` is comparable to $`\|\zeta\| + \|n\|`, and the
decay of {lean}`f` absorbs the weights and the polynomial growth of {lean}`g`. -/
private theorem bound_of_mul_add_le {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hsep : κ * (‖ζ‖ + ‖n‖) ≤ ‖ζ - n‖) {B Cg : ℝ}
    (hB : (1 + ‖ζ - n‖) ^ (N + P + k) * ‖f (ζ - n)‖ ≤ B) (hCg : 0 ≤ Cg)
    (hg : ‖g n.snd‖ ≤ Cg * (1 + ‖n.snd‖) ^ k) :
    (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * ‖f (ζ - n) * g n.snd‖) ≤ (κ⁻¹) ^ (N + P + k) * B * Cg := by
  have hsnd : 1 + ‖n.snd‖ ≤ 1 + ‖ζ‖ + ‖n‖ := by
    have := WithLp.norm_snd_le (x := n)
    linarith [norm_nonneg ζ]
  have hsum : 1 + ‖ζ‖ + ‖n‖ ≤ κ⁻¹ * (1 + ‖ζ - n‖) := by
    rw [le_inv_mul_iff₀ hκ]
    nlinarith [norm_nonneg ζ, norm_nonneg n]
  have hpow : (1 + ‖ζ‖) ^ N * (1 + ‖n‖) ^ P * (1 + ‖n.snd‖) ^ k ≤
      (κ⁻¹ * (1 + ‖ζ - n‖)) ^ (N + P + k) := by
    have h₁ : (1 + ‖ζ‖) ^ N ≤ (1 + ‖ζ‖ + ‖n‖) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg n]) N
    have h₂ : (1 + ‖n‖) ^ P ≤ (1 + ‖ζ‖ + ‖n‖) ^ P :=
      pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg ζ]) P
    have h₃ : (1 + ‖n.snd‖) ^ k ≤ (1 + ‖ζ‖ + ‖n‖) ^ k := pow_le_pow_left₀ (by positivity) hsnd k
    calc (1 + ‖ζ‖) ^ N * (1 + ‖n‖) ^ P * (1 + ‖n.snd‖) ^ k
        ≤ (1 + ‖ζ‖ + ‖n‖) ^ N * (1 + ‖ζ‖ + ‖n‖) ^ P * (1 + ‖ζ‖ + ‖n‖) ^ k :=
          mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃ (by positivity)
            (by positivity)
      _ = (1 + ‖ζ‖ + ‖n‖) ^ (N + P + k) := by rw [pow_add, pow_add]
      _ ≤ _ := by gcongr
  rw [norm_mul]
  calc (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * (‖f (ζ - n)‖ * ‖g n.snd‖))
      ≤ (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * (‖f (ζ - n)‖ * (Cg * (1 + ‖n.snd‖) ^ k))) := by
        gcongr
    _ = ((1 + ‖ζ‖) ^ N * (1 + ‖n‖) ^ P * (1 + ‖n.snd‖) ^ k) * ‖f (ζ - n)‖ * Cg := by ring
    _ ≤ (κ⁻¹ * (1 + ‖ζ - n‖)) ^ (N + P + k) * ‖f (ζ - n)‖ * Cg := by gcongr
    _ = (κ⁻¹) ^ (N + P + k) * ((1 + ‖ζ - n‖) ^ (N + P + k) * ‖f (ζ - n)‖) * Cg := by
        rw [mul_pow]; ring
    _ ≤ _ := by gcongr

/-- *Decay of the terms of the lattice series.* Let {lean}`f` decay rapidly, and let the functions
$`G(i)` grow at most polynomially and decay rapidly on {lean}`A₂`, with bounds independent of $`i`.
If every covector $`n` off the two regions
$`\{\operatorname{fst}(n) \in A_1,\ c \|\operatorname{snd}(n)\| \le \|\operatorname{fst}(n)\|\}` and
$`\{\operatorname{snd}(n) \in A_2,\ c \|\operatorname{fst}(n)\| \le \|\operatorname{snd}(n)\|\}` is
far from the cone {lean}`V`, then the weighted products
$`(1 + \|\zeta\|)^N (1 + \|n\|)^P \|f(\zeta - n)\, G(i, \operatorname{snd}(n))\|`, for
$`\zeta \in V`, are bounded by $`C (1 + \|\operatorname{fst}(n)\|)^K`, and by $`C` when
$`\operatorname{fst}(n) \notin A_1`, with $`C` and $`K` independent of $`i`. -/
private theorem exists_bound_of_offRegions {A₁ : Set E} {A₂ : Set D} {c κ : ℝ} (hc : 0 < c)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {V : Set (WithLp 2 (E × D))}
    (hsep : ∀ ζ ∈ V, ∀ n, offRegions A₁ A₂ c n → κ * (‖ζ‖ + ‖n‖) ≤ ‖ζ - n‖)
    (hf : ∀ M : ℕ, ∃ B, ∀ v, (1 + ‖v‖) ^ M * ‖f v‖ ≤ B) {ι : Type*} {G : ι → D → ℂ}
    (hg : ∃ (C : ℝ) (k : ℕ), ∀ i b, ‖G i b‖ ≤ C * (1 + ‖b‖) ^ k)
    (hgA : ∀ M : ℕ, ∃ C, ∀ i, ∀ b ∈ A₂, (1 + ‖b‖) ^ M * ‖G i b‖ ≤ C) (N P : ℕ) :
    ∃ (C : ℝ) (K : ℕ), ∀ i, ∀ ζ ∈ V, ∀ n,
      (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * ‖f (ζ - n) * G i n.snd‖) ≤ C * (1 + ‖n.fst‖) ^ K ∧
      (n.fst ∉ A₁ → (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * ‖f (ζ - n) * G i n.snd‖) ≤ C) := by
  obtain ⟨Cg, k, hCg⟩ := hg
  obtain ⟨B₁, hB₁⟩ := hf N
  obtain ⟨B₂, hB₂⟩ := hf (N + P + k)
  obtain ⟨Dg, hDg⟩ := hgA (N + P)
  set Cg' := max Cg 0
  have hCg' : ∀ i b, ‖G i b‖ ≤ Cg' * (1 + ‖b‖) ^ k := fun i b ↦
    (hCg i b).trans (by gcongr; exact le_max_left _ _)
  have hB₂0 : 0 ≤ B₂ := (by positivity : (0 : ℝ) ≤ (1 + ‖(0 : WithLp 2 (E × D))‖) ^ (N + P + k) *
    ‖f 0‖).trans (hB₂ 0)
  set C₁ := B₁ * Cg' * (1 + c⁻¹) ^ (N + P + k)
  set C₂ := B₁ * (1 + c⁻¹) ^ (N + P) * Dg
  set C₃ := (κ⁻¹) ^ (N + P + k) * B₂ * Cg'
  have hC₃ : 0 ≤ C₃ := by positivity
  set C := max C₁ (max C₂ C₃)
  have hC : 0 ≤ C := hC₃.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, N + P + k, fun i ζ hζ n ↦ ?_⟩
  have hK : C ≤ C * (1 + ‖n.fst‖) ^ (N + P + k) :=
    le_mul_of_one_le_right hC (one_le_pow₀ (by linarith [norm_nonneg n.fst]))
  by_cases h₁ : n.fst ∈ A₁ ∧ c * ‖n.snd‖ ≤ ‖n.fst‖
  · have h := bound_of_mul_norm_snd_le (ζ := ζ) (P := P) hc h₁.2 (hB₁ _) (le_max_right _ _)
      (hCg' i _)
    exact ⟨h.trans (by gcongr; exact le_max_left _ _), fun h' ↦ (h' h₁.1).elim⟩
  have hbound : (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * ‖f (ζ - n) * G i n.snd‖) ≤ C := by
    by_cases h₂ : n.snd ∈ A₂ ∧ c * ‖n.fst‖ ≤ ‖n.snd‖
    · exact (bound_of_mul_norm_fst_le (ζ := ζ) hc h₂.2 (hB₁ _) (hDg i _ h₂.1)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (bound_of_mul_add_le (P := P) hκ hκ1 (hsep ζ hζ n ⟨h₁, h₂⟩) (hB₂ _) (le_max_right _ _)
        (hCg' i _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨hbound.trans hK, fun _ ↦ hbound⟩

end Decay

/-! ### The lattice series of the tensor product -/

section Lattice

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace D] [BorelSpace D]
  (L : Submodule ℤ (WithLp 2 (E × D))) (A₁ : Set E)

/-- The terms
$`\operatorname{covolume}(L)^{-1} f(\zeta + m)\, g(-\operatorname{snd}(m))\, h(-\operatorname{fst}(m))`
of the lattice series of the tensor product, for the {lean}`m` with
$`-\operatorname{fst}(m) \in A_1`. -/
private def goodTerm (f : WithLp 2 (E × D) → ℂ) (h : E → ℂ) (g : D → ℂ) (ζ : WithLp 2 (E × D))
    (m : ZLattice.dual L) : ℂ :=
  {m : ZLattice.dual L | -(m : WithLp 2 (E × D)).fst ∈ A₁}.indicator
    (fun m ↦ (ZLattice.covolume L : ℂ)⁻¹ * (f (ζ + m) * g (-(m : WithLp 2 (E × D)).snd) *
      h (-(m : WithLp 2 (E × D)).fst))) m

/-- The coefficients $`\operatorname{covolume}(L)^{-1} f(\zeta + m)\, g(-\operatorname{snd}(m))` of
the lattice series of the tensor product, for the {lean}`m` with
$`-\operatorname{fst}(m) \notin A_1`. -/
private def badCoeff (f : WithLp 2 (E × D) → ℂ) (g : D → ℂ) (ζ : WithLp 2 (E × D))
    (m : ZLattice.dual L) : ℂ :=
  {m : ZLattice.dual L | -(m : WithLp 2 (E × D)).fst ∉ A₁}.indicator
    (fun m ↦ (ZLattice.covolume L : ℂ)⁻¹ * (f (ζ + m) * g (-(m : WithLp 2 (E × D)).snd))) m

variable {L A₁}

/-! The values of {name}`goodTerm` and {name}`badCoeff` on either side of the split
$`-\operatorname{fst}(m) \in A_1`. -/

section Split

variable {f : WithLp 2 (E × D) → ℂ} {h : E → ℂ} {g : D → ℂ} {ζ : WithLp 2 (E × D)}
  {m : ZLattice.dual L}

private theorem goodTerm_of_mem (hm : -(m : WithLp 2 (E × D)).fst ∈ A₁) :
    goodTerm L A₁ f h g ζ m = (ZLattice.covolume L : ℂ)⁻¹ * (f (ζ + m) *
      g (-(m : WithLp 2 (E × D)).snd) * h (-(m : WithLp 2 (E × D)).fst)) :=
  indicator_of_mem (s := {m : ZLattice.dual L | -(m : WithLp 2 (E × D)).fst ∈ A₁}) hm _

private theorem goodTerm_of_notMem (hm : -(m : WithLp 2 (E × D)).fst ∉ A₁) :
    goodTerm L A₁ f h g ζ m = 0 :=
  indicator_of_notMem (s := {m : ZLattice.dual L | -(m : WithLp 2 (E × D)).fst ∈ A₁}) hm _

private theorem badCoeff_of_mem (hm : -(m : WithLp 2 (E × D)).fst ∈ A₁) :
    badCoeff L A₁ f g ζ m = 0 :=
  indicator_of_notMem (s := {m : ZLattice.dual L | -(m : WithLp 2 (E × D)).fst ∉ A₁})
    (not_not_intro hm) _

private theorem badCoeff_of_notMem (hm : -(m : WithLp 2 (E × D)).fst ∉ A₁) :
    badCoeff L A₁ f g ζ m =
      (ZLattice.covolume L : ℂ)⁻¹ * (f (ζ + m) * g (-(m : WithLp 2 (E × D)).snd)) :=
  indicator_of_mem (s := {m : ZLattice.dual L | -(m : WithLp 2 (E × D)).fst ∉ A₁}) hm _

end Split

variable {Ω : Opens E} {O : Opens D} {V : Opens (E × D)} {W : Opens (WithLp 2 (E × D))}
  (hV : (V : Set (E × D)) = (Ω : Set E) ×ˢ (O : Set D))
  (hW : MapsTo (prodContinuousLinearEquiv 2 ℝ E D) W V)

/-- *The splitting of the lattice series of the tensor product.* For a product cutoff
$`\chi (x, y) = \chi_1 x \chi_2 y` equal to one on the support of {lean}`φ`, the localized Fourier
transform of $`S \otimes T` with cutoff {lean}`φ` at {lean}`ζ` is the sum of the terms of its
lattice series with $`-\operatorname{fst}(m) \in A_1`, and of the pairing of {lean}`S` with the
series of the remaining terms, a smooth function supported in {lean}`tsupport χ₁`. -/
private theorem localFourier_tensorProduct_eq_add (S : 𝓓'(Ω, ℂ)) (T : 𝓓'(O, ℂ)) {χ₁ : 𝓓(Ω, ℂ)}
    {χ₂ : 𝓓(O, ℂ)} {χ : 𝓓(W, ℂ)} (hχ : ∀ p, χ p = χ₁ p.fst * χ₂ p.snd) [DiscreteTopology L]
    [IsZLattice ℝ L] (hL : ∀ p ∈ tsupport χ, ∀ ℓ ∈ L, p + ℓ ∈ tsupport χ → ℓ = 0)
    {φ : 𝓓(W, ℂ)} (hφ : EqOn (χ : WithLp 2 (E × D) → ℂ) 1 (support φ)) (ζ : WithLp 2 (E × D))
    (hgood : Summable (goodTerm L A₁ (𝓕 (φ : WithLp 2 (E × D) → ℂ)) (S.localFourier χ₁)
      (T.localFourier χ₂) ζ))
    (hbad : Summable fun m ↦ badCoeff L A₁ (𝓕 (φ : WithLp 2 (E × D) → ℂ)) (T.localFourier χ₂) ζ m
      • χ₁.toSupportedInTSupport.modulate (m : WithLp 2 (E × D)).fst) :
    (transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hW
        (S.tensorProduct T hV.subset)).localFourier φ ζ =
      (∑' m, goodTerm L A₁ (𝓕 (φ : WithLp 2 (E × D) → ℂ)) (S.localFourier χ₁)
        (T.localFourier χ₂) ζ m) +
      S.complexPairing (ofSupportedIn χ₁.tsupport_subset (∑' m, badCoeff L A₁
        (𝓕 (φ : WithLp 2 (E × D) → ℂ)) (T.localFourier χ₂) ζ m •
          χ₁.toSupportedInTSupport.modulate (m : WithLp 2 (E × D)).fst)) := by
  set f : WithLp 2 (E × D) → ℂ := 𝓕 (φ : WithLp 2 (E × D) → ℂ)
  -- The terms with `-m.fst ∉ A₁` sum to the pairing of `S` with the series of modulated cutoffs.
  have hb := hasSum_mul_localFourier_neg S χ₁ hbad
  refine ((hasSum_fourier_add_mul_localFourier _ χ L hL hφ ζ).unique
    ((hgood.hasSum.add hb).congr_fun fun m ↦ ?_))
  rw [localFourier_transportCLM_tensorProduct S T hV hW hχ, WithLp.neg_fst, WithLp.neg_snd,
    add_comm (m : WithLp 2 (E × D)) ζ]
  by_cases hm : -(m : WithLp 2 (E × D)).fst ∈ A₁
  · rw [goodTerm_of_mem hm, badCoeff_of_mem hm, zero_mul, add_zero]
    ring
  · rw [goodTerm_of_notMem hm, badCoeff_of_notMem hm, zero_add]
    ring

/-! ### Estimates for the two parts -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace D] [BorelSpace D] in
/-- The bounds of {name}`exists_bound_of_offRegions` at $`n = -m`. -/
private theorem bound_neg {f : WithLp 2 (E × D) → ℂ} {g : D → ℂ} {ζ : WithLp 2 (E × D)} {N P : ℕ}
    {B : ℝ} (m : WithLp 2 (E × D))
    (h : (1 + ‖ζ‖) ^ N * ((1 + ‖-m‖) ^ P * ‖f (ζ - -m) * g (-m).snd‖) ≤ B) :
    (1 + ‖ζ‖) ^ N * ((1 + ‖m‖) ^ P * ‖f (ζ + m) * g (-m.snd)‖) ≤ B := by
  simpa only [norm_neg, sub_neg_eq_add, WithLp.neg_snd] using h

/-- *A term with $`-\operatorname{fst}(m) \in A_1`.* If the weighted products of {lean}`f` and
{lean}`g` are bounded by $`C (1 + \|\operatorname{fst}(n)\|)^K` and {lean}`h` decays to order
{lean}`K` on {lean}`A₁` with constant {lean}`σ`, then the term of index {lean}`m` is at most
$`\|\operatorname{covolume}(L)^{-1}\| C \sigma (1 + \|\zeta\|)^{-N} (1 + \|m\|)^{-q}`. -/
private theorem norm_goodTerm_le {f : WithLp 2 (E × D) → ℂ} {h : E → ℂ} {g : D → ℂ}
    {ζ : WithLp 2 (E × D)} {N q K : ℕ} {C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ)
    (hfg : ∀ n : WithLp 2 (E × D),
      (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ q * ‖f (ζ - n) * g n.snd‖) ≤ C * (1 + ‖n.fst‖) ^ K)
    (hh : ∀ a ∈ A₁, (1 + ‖a‖) ^ K * ‖h a‖ ≤ σ) (m : ZLattice.dual L) :
    ‖goodTerm L A₁ f h g ζ m‖ ≤ ‖(ZLattice.covolume L : ℂ)⁻¹‖ * C * σ * ((1 + ‖ζ‖) ^ N)⁻¹ *
      ((1 + ‖(m : WithLp 2 (E × D))‖) ^ q)⁻¹ := by
  set a : ℂ := (ZLattice.covolume L : ℂ)⁻¹
  by_cases hm : -(m : WithLp 2 (E × D)).fst ∈ A₁
  · rw [goodTerm_of_mem hm, norm_mul, norm_mul]
    have H := bound_neg (m : WithLp 2 (E × D)) (hfg (-(m : WithLp 2 (E × D))))
    have Hh := hh _ hm
    rw [WithLp.neg_fst, norm_neg] at H
    rw [norm_neg] at Hh
    have hW : 0 < (1 + ‖ζ‖) ^ N * (1 + ‖(m : WithLp 2 (E × D))‖) ^ q := by positivity
    have key : ‖f (ζ + ↑m) * g (-(m : WithLp 2 (E × D)).snd)‖ * ‖h (-(m : WithLp 2 (E × D)).fst)‖ *
        ((1 + ‖ζ‖) ^ N * (1 + ‖(m : WithLp 2 (E × D))‖) ^ q) ≤ C * σ :=
      calc _ = ((1 + ‖ζ‖) ^ N * ((1 + ‖(m : WithLp 2 (E × D))‖) ^ q *
            ‖f (ζ + ↑m) * g (-(m : WithLp 2 (E × D)).snd)‖)) *
              ‖h (-(m : WithLp 2 (E × D)).fst)‖ := by ring
        _ ≤ (C * (1 + ‖(m : WithLp 2 (E × D)).fst‖) ^ K) *
              ‖h (-(m : WithLp 2 (E × D)).fst)‖ := by gcongr
        _ = C * ((1 + ‖(m : WithLp 2 (E × D)).fst‖) ^ K * ‖h (-(m : WithLp 2 (E × D)).fst)‖) := by
            ring
        _ ≤ C * σ := by gcongr
    have key' : ‖f (ζ + ↑m) * g (-(m : WithLp 2 (E × D)).snd)‖ *
        ‖h (-(m : WithLp 2 (E × D)).fst)‖ ≤
          C * σ * ((1 + ‖ζ‖) ^ N)⁻¹ * ((1 + ‖(m : WithLp 2 (E × D))‖) ^ q)⁻¹ := by
      rw [mul_assoc (C * σ), ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hW]
      exact key
    calc _ ≤ ‖a‖ * (C * σ * ((1 + ‖ζ‖) ^ N)⁻¹ * ((1 + ‖(m : WithLp 2 (E × D))‖) ^ q)⁻¹) := by
          gcongr
      _ = _ := by ring
  · rw [goodTerm_of_notMem hm, norm_zero]
    positivity

/-- *The terms with $`-\operatorname{fst}(m) \in A_1`.* Under the hypotheses of
{name}`norm_goodTerm_le`, the sum of these terms decays to order {lean}`N` in {lean}`ζ`. -/
private theorem one_add_norm_pow_mul_norm_tsum_goodTerm_le {f : WithLp 2 (E × D) → ℂ}
    {h : E → ℂ} {g : D → ℂ} {ζ : WithLp 2 (E × D)} {N q K : ℕ} {C σ : ℝ} (hC : 0 ≤ C)
    (hσ : 0 ≤ σ)
    (hfg : ∀ n : WithLp 2 (E × D),
      (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ q * ‖f (ζ - n) * g n.snd‖) ≤ C * (1 + ‖n.fst‖) ^ K)
    (hh : ∀ a ∈ A₁, (1 + ‖a‖) ^ K * ‖h a‖ ≤ σ)
    (hq : Summable fun m : ZLattice.dual L ↦ ((1 + ‖(m : WithLp 2 (E × D))‖) ^ q)⁻¹) :
    Summable (goodTerm L A₁ f h g ζ) ∧
      (1 + ‖ζ‖) ^ N * ‖∑' m, goodTerm L A₁ f h g ζ m‖ ≤ ‖(ZLattice.covolume L : ℂ)⁻¹‖ * C * σ *
        ∑' m : ZLattice.dual L, ((1 + ‖(m : WithLp 2 (E × D))‖) ^ q)⁻¹ := by
  have hle := norm_goodTerm_le (L := L) hC hσ hfg hh
  refine ⟨Summable.of_norm_bounded (hq.mul_left _) hle, ?_⟩
  calc (1 + ‖ζ‖) ^ N * ‖∑' m, goodTerm L A₁ f h g ζ m‖
      ≤ (1 + ‖ζ‖) ^ N * (‖(ZLattice.covolume L : ℂ)⁻¹‖ * C * σ * ((1 + ‖ζ‖) ^ N)⁻¹ *
          ∑' m : ZLattice.dual L, ((1 + ‖(m : WithLp 2 (E × D))‖) ^ q)⁻¹) := by
        gcongr
        exact tsum_of_norm_bounded (hq.hasSum.mul_left _) hle
    _ = _ := by field_simp

/-- *A coefficient with $`-\operatorname{fst}(m) \notin A_1`.* If the weighted products of {lean}`f`
and {lean}`g` are bounded by {lean}`C` for $`\operatorname{fst}(n) \notin A_1`, then
$`(1 + \|\zeta\|)^N \|\operatorname{badCoeff}(m)\| (1 + \|m\|)^P \le \|\operatorname{covolume}(L)^{-1}\| C`.
-/
private theorem one_add_pow_mul_norm_badCoeff_le {f : WithLp 2 (E × D) → ℂ} {g : D → ℂ}
    {ζ : WithLp 2 (E × D)} {N P : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ n : WithLp 2 (E × D), n.fst ∉ A₁ →
      (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * ‖f (ζ - n) * g n.snd‖) ≤ C) (m : ZLattice.dual L) :
    (1 + ‖ζ‖) ^ N * ‖badCoeff L A₁ f g ζ m‖ * (1 + ‖(m : WithLp 2 (E × D))‖) ^ P ≤
      ‖(ZLattice.covolume L : ℂ)⁻¹‖ * C := by
  by_cases hm : -(m : WithLp 2 (E × D)).fst ∈ A₁
  · rw [badCoeff_of_mem hm, norm_zero, mul_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) hC
  · rw [badCoeff_of_notMem hm, norm_mul]
    have H := bound_neg (m : WithLp 2 (E × D))
      (hfg (-(m : WithLp 2 (E × D))) (by rwa [WithLp.neg_fst]))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left H (norm_nonneg _))
    ring

/-- *The terms of the series off {lean}`A₁`, weighted.* If the weighted products of {lean}`f` and
{lean}`g` are bounded by {lean}`C` to order $`q + k` in $`n` for
$`\operatorname{fst}(n) \notin A_1`, then the products of the weighted coefficients with the
{lean}`k`-th seminorms of the modulated cutoffs are bounded by a constant times $`(1 + \|m\|)^{-q}`.
-/
private theorem one_add_pow_mul_norm_badCoeff_mul_seminorm_le {Ω : Opens E} (χ₁ : 𝓓(Ω, ℂ))
    {f : WithLp 2 (E × D) → ℂ} {g : D → ℂ} {ζ : WithLp 2 (E × D)} {N q k : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hfg : ∀ n : WithLp 2 (E × D), n.fst ∉ A₁ →
      (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ (q + k) * ‖f (ζ - n) * g n.snd‖) ≤ C) (m : ZLattice.dual L) :
    (1 + ‖ζ‖) ^ N * ‖badCoeff L A₁ f g ζ m‖ *
        N[ℂ]_{⟨tsupport χ₁, χ₁.hasCompactSupport.isCompact⟩, k}
          (χ₁.toSupportedInTSupport.modulate (m : WithLp 2 (E × D)).fst) ≤
      ‖(ZLattice.covolume L : ℂ)⁻¹‖ * C * (ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤
        ⟨tsupport χ₁, χ₁.hasCompactSupport.isCompact⟩ k χ₁.toSupportedInTSupport *
          (1 + 2 * π) ^ k) * ((1 + ‖(m : WithLp 2 (E × D))‖) ^ q)⁻¹ := by
  set Sk := ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤
    ⟨tsupport χ₁, χ₁.hasCompactSupport.isCompact⟩ k χ₁.toSupportedInTSupport
  have _hSk : 0 ≤ Sk := apply_nonneg _ _
  have h := one_add_pow_mul_norm_badCoeff_le (L := L) (A₁ := A₁) (P := q + k) hC hfg m
  rw [pow_add] at h
  have hmod := χ₁.toSupportedInTSupport.seminorm_modulate_le_of_norm_le
    (WithLp.norm_fst_le (x := (m : WithLp 2 (E × D)))) k
  rw [le_mul_inv_iff₀ (by positivity)]
  calc (1 + ‖ζ‖) ^ N * ‖badCoeff L A₁ f g ζ m‖ *
        N[ℂ]_{⟨tsupport χ₁, χ₁.hasCompactSupport.isCompact⟩, k}
          (χ₁.toSupportedInTSupport.modulate (m : WithLp 2 (E × D)).fst) *
          (1 + ‖(m : WithLp 2 (E × D))‖) ^ q
      ≤ (1 + ‖ζ‖) ^ N * ‖badCoeff L A₁ f g ζ m‖ *
          (Sk * (1 + 2 * π) ^ k * (1 + ‖(m : WithLp 2 (E × D))‖) ^ k) *
          (1 + ‖(m : WithLp 2 (E × D))‖) ^ q := by gcongr
    _ = (1 + ‖ζ‖) ^ N * ‖badCoeff L A₁ f g ζ m‖ *
          ((1 + ‖(m : WithLp 2 (E × D))‖) ^ q * (1 + ‖(m : WithLp 2 (E × D))‖) ^ k) *
            (Sk * (1 + 2 * π) ^ k) := by ring
    _ ≤ _ := by gcongr

/-- The series of the modulated cutoffs with the coefficients off {lean}`A₁` converges in
$`\mathcal{D}_K`. -/
private theorem summable_badCoeff_smul_modulate [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Opens E} (χ₁ : 𝓓(Ω, ℂ)) {f : WithLp 2 (E × D) → ℂ} {g : D → ℂ}
    {ζ : WithLp 2 (E × D)} {N : ℕ}
    (hfg : ∀ P : ℕ, ∃ C, ∀ n : WithLp 2 (E × D), n.fst ∉ A₁ →
      (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * ‖f (ζ - n) * g n.snd‖) ≤ C) :
    Summable fun m ↦ badCoeff L A₁ f g ζ m •
      χ₁.toSupportedInTSupport.modulate (m : WithLp 2 (E × D)).fst := by
  set q := Module.finrank ℤ (ZLattice.dual L) + 1
  have hq := ZLattice.summable_one_add_norm_pow_inv (ZLattice.dual L) (r := q) (by omega)
  choose C hC using hfg
  have hζ : 0 < (1 + ‖ζ‖) ^ N := by positivity
  set b : ℕ → ZLattice.dual L → ℝ := fun k m ↦
    ‖(ZLattice.covolume L : ℂ)⁻¹‖ * max (C (q + k)) 0 * (ContDiffMapSupportedIn.supSeminorm ℂ E
      ℂ ⊤ ⟨tsupport χ₁, χ₁.hasCompactSupport.isCompact⟩ k χ₁.toSupportedInTSupport *
        (1 + 2 * π) ^ k) * ((1 + ‖(m : WithLp 2 (E × D))‖) ^ q)⁻¹ / (1 + ‖ζ‖) ^ N
  have hb (k : ℕ) : Summable (b k) := (hq.mul_left _).div_const _
  refine (ContDiffMapSupportedIn.withSeminorms ..).summable_smul_of_le hb fun k m ↦ ?_
  have h := one_add_pow_mul_norm_badCoeff_mul_seminorm_le (A₁ := A₁) χ₁
    (le_max_right (C (q + k)) 0) (fun n hn ↦ (hC (q + k) n hn).trans (le_max_left _ _)) m
  rw [le_div_iff₀ hζ]
  linarith

/-- *The weighted Fourier series of the terms with $`-\operatorname{fst}(m) \notin A_1` form a
bounded set.* If the weighted products of {lean}`f` and of the functions $`G(i)` are bounded for
$`\operatorname{fst}(n) \notin A_1`, to every order in $`n`, uniformly in $`i` and in
$`\zeta \in \Lambda`, then the series of the modulated cutoffs with the coefficients of these terms
weighted by $`(1 + \|\zeta\|)^N` form a von Neumann bounded set of smooth functions supported in
{lean}`tsupport χ₁`. -/
private theorem isVonNBounded_range_tsum [DiscreteTopology L] [IsZLattice ℝ L]
    {Λ : Set (WithLp 2 (E × D))} {Ω : Opens E} (χ₁ : 𝓓(Ω, ℂ)) {f : WithLp 2 (E × D) → ℂ}
    {ι : Type*} {G : ι → D → ℂ} (N : ℕ)
    (hfg : ∀ P : ℕ, ∃ C, ∀ i, ∀ ζ ∈ Λ, ∀ n : WithLp 2 (E × D), n.fst ∉ A₁ →
      (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * ‖f (ζ - n) * G i n.snd‖) ≤ C) :
    Bornology.IsVonNBounded ℂ (range fun x : ι × Λ ↦ ∑' m : ZLattice.dual L,
      ((((1 + ‖(x.2 : WithLp 2 (E × D))‖) ^ N : ℝ) : ℂ) * badCoeff L A₁ f (G x.1) x.2 m) •
        χ₁.toSupportedInTSupport.modulate (m : WithLp 2 (E × D)).fst) := by
  set q := Module.finrank ℤ (ZLattice.dual L) + 1
  have hq := ZLattice.summable_one_add_norm_pow_inv (ZLattice.dual L) (r := q) (by omega)
  set K : Compacts E := ⟨tsupport χ₁, χ₁.hasCompactSupport.isCompact⟩
  choose C hC using hfg
  set Sk : ℕ → ℝ := fun k ↦
    ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K k χ₁.toSupportedInTSupport
  set b : ℕ → ZLattice.dual L → ℝ := fun k m ↦
    ‖(ZLattice.covolume L : ℂ)⁻¹‖ * max (C (q + k)) 0 * (Sk k * (1 + 2 * π) ^ k) *
      ((1 + ‖(m : WithLp 2 (E × D))‖) ^ q)⁻¹
  have hb (k : ℕ) : Summable (b k) := hq.mul_left _
  set c : ι × Λ → ZLattice.dual L → ℂ := fun x m ↦
    (((1 + ‖(x.2 : WithLp 2 (E × D))‖) ^ N : ℝ) : ℂ) * badCoeff L A₁ f (G x.1) x.2 m
  have hbound (x : ι × Λ) (k : ℕ) (m : ZLattice.dual L) :
      ‖c x m‖ * N[ℂ]_{K, k} (χ₁.toSupportedInTSupport.modulate (m : WithLp 2 (E × D)).fst) ≤
        b k m := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact one_add_pow_mul_norm_badCoeff_mul_seminorm_le χ₁ (le_max_right _ _)
      (fun n hn ↦ (hC (q + k) x.1 x.2 x.2.property n hn).trans (le_max_left _ _)) m
  exact (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K).isVonNBounded_range_tsum_smul_of_le hb
    hbound

/-! ### The seminorms of the tensor product -/

variable {Γ₁ : Set (E × E)}

/-- *The seminorm estimate for a product cutoff.* Let $`\chi (x, y) = \chi_1 x \chi_2 y` be equal to
one on the support of {lean}`φ`, let {lean}`A₁` be a closed cone avoiding {lean}`Γ₁` over
{lean}`tsupport χ₁`, and let every covector off the two regions of {lean}`offRegions A₁ A₂ c` be far
from the cone {lean}`Λ`. Let {lean}`B` be a set of distributions $`T` whose localized Fourier
transforms $`T(\chi_2 e_{\eta})` grow at most polynomially and decay rapidly on {lean}`A₂`, with
bounds independent of $`T \in B`. Then
$`(1 + \|\zeta\|)^N \|(S \otimes T) (\varphi e_{\zeta})\| \le p S` for $`T \in B`,
$`\zeta \in \Lambda` and one continuous seminorm $`p` of $`\mathcal{D}'_{\Gamma_1}(\Omega)`. -/
private theorem exists_seminorm_localFourier_tensorProduct_le_of_cutoff {B : Set 𝓓'(O, ℂ)}
    {χ₁ : 𝓓(Ω, ℂ)} {χ₂ : 𝓓(O, ℂ)} {χ : 𝓓(W, ℂ)} (hχ : ∀ p, χ p = χ₁ p.fst * χ₂ p.snd)
    {A₁ : Set E} {A₂ : Set D} (hA₁ : IsClosed A₁) (hA₁c : ∀ t : ℝ, 0 < t → ∀ a ∈ A₁, t • a ∈ A₁)
    (hχ₁Γ : Disjoint (tsupport χ₁ ×ˢ A₁) Γ₁)
    (hBg : ∃ (C : ℝ) (k : ℕ), ∀ T ∈ B, ∀ b, ‖T.localFourier χ₂ b‖ ≤ C * (1 + ‖b‖) ^ k)
    (hBA : ∀ M : ℕ, ∃ C, ∀ T ∈ B, ∀ b ∈ A₂, (1 + ‖b‖) ^ M * ‖T.localFourier χ₂ b‖ ≤ C)
    {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hκ1 : κ ≤ 1) {Λ : Set (WithLp 2 (E × D))}
    (hsep : ∀ ζ ∈ Λ, ∀ n, offRegions A₁ A₂ c n → κ * (‖ζ‖ + ‖n‖) ≤ ‖ζ - n‖) {φ : 𝓓(W, ℂ)}
    (hφ : EqOn (χ : WithLp 2 (E × D) → ℂ) 1 (support φ)) (N : ℕ) :
    ∃ p : Seminorm ℂ (WaveFrontSpace Ω Γ₁), Continuous p ∧ ∀ u : WaveFrontSpace Ω Γ₁, ∀ T ∈ B,
      ∀ ζ ∈ Λ, (1 + ‖ζ‖) ^ N * ‖(transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hW
        (u.toDistribution.tensorProduct T hV.subset)).localFourier φ ζ‖ ≤ p u := by
  obtain ⟨L, _, _, hL⟩ :=
    ZLattice.exists_forall_add_mem_eq_zero_of_isBounded χ.hasCompactSupport.isCompact.isBounded
  set q := Module.finrank ℤ (ZLattice.dual L) + 1
  have hq := ZLattice.summable_one_add_norm_pow_inv (ZLattice.dual L) (r := q) (by omega)
  set f : WithLp 2 (E × D) → ℂ := 𝓕 (φ : WithLp 2 (E × D) → ℂ)
  set G : B → D → ℂ := fun T ↦ (T : 𝓓'(O, ℂ)).localFourier χ₂
  have hf : ∀ M : ℕ, ∃ B, ∀ v, (1 + ‖v‖) ^ M * ‖f v‖ ≤ B :=
    exists_one_add_norm_pow_mul_norm_fourier_le φ.contDiff φ.hasCompactSupport
  have hbound := exists_bound_of_offRegions hc hκ hκ1 hsep hf (G := G)
    (hBg.imp fun _ ↦ Exists.imp fun _ h T ↦ h T T.property)
    (fun M ↦ (hBA M).imp fun _ h T ↦ h T T.property)
  obtain ⟨C, K, hCK⟩ := hbound N q
  -- The seminorm `‖S‖_{χ₁,A₁,K}` controls the terms with `-m.fst ∈ A₁`.
  set i : WaveFrontSeminormIndex Ω Γ₁ := ⟨χ₁, A₁, K, hA₁, hA₁c, hχ₁Γ⟩
  -- The terms with `-m.fst ∉ A₁` pair `S` with the members of a bounded set.
  have hbad (P : ℕ) : ∃ C, ∀ T : B, ∀ ζ ∈ Λ, ∀ n : WithLp 2 (E × D), n.fst ∉ A₁ →
      (1 + ‖ζ‖) ^ N * ((1 + ‖n‖) ^ P * ‖f (ζ - n) * G T n.snd‖) ≤ C :=
    let ⟨C, _, h⟩ := hbound N P
    ⟨C, fun T ζ hζ n hn ↦ (h T ζ hζ n).2 hn⟩
  obtain ⟨p', hp', hp'le⟩ :=
    WaveFrontSpace.exists_continuous_seminorm_norm_complexPairing_le_of_isVonNBounded (Γ := Γ₁)
      χ₁.tsupport_subset (isVonNBounded_range_tsum (L := L) (A₁ := A₁) (Λ := Λ) χ₁ N hbad)
  set K₀ : ℝ := ‖(ZLattice.covolume L : ℂ)⁻¹‖ * max C 0 *
    ∑' m : ZLattice.dual L, ((1 + ‖(m : WithLp 2 (E × D))‖) ^ q)⁻¹ with hK₀def
  have hK₀ : 0 ≤ K₀ := by positivity
  refine ⟨K₀.toNNReal • WaveFrontSpace.seminorm i + p',
    ((WaveFrontSpace.continuous_seminorm i).const_smul _).add hp', fun u T hT ζ hζ ↦ ?_⟩
  set S := u.toDistribution
  obtain ⟨hgood, hgoodle⟩ := one_add_norm_pow_mul_norm_tsum_goodTerm_le (L := L) (A₁ := A₁)
    (h := S.localFourier χ₁) (le_max_right C 0) (apply_nonneg _ u)
    (fun n ↦ (hCK ⟨T, hT⟩ ζ hζ n).1.trans (by gcongr; exact le_max_left _ _))
    (fun a ha ↦ WaveFrontSpace.le_seminorm i u ha) hq
  have hsum := summable_badCoeff_smul_modulate (L := L) (A₁ := A₁) χ₁ (N := N)
    fun P ↦ (hbad P).imp fun _ h n hn ↦ h ⟨T, hT⟩ ζ hζ n hn
  rw [localFourier_tensorProduct_eq_add hV hW S T hχ hL hφ ζ hgood hsum]
  -- The terms off `A₁`: the weighted series lies in the bounded set of `isVonNBounded_range_tsum`.
  have hbadle := hp'le u (∑' m : ZLattice.dual L,
      ((((1 + ‖ζ‖) ^ N : ℝ) : ℂ) * badCoeff L A₁ f (G ⟨T, hT⟩) ζ m) •
        χ₁.toSupportedInTSupport.modulate (m : WithLp 2 (E × D)).fst)
    ⟨(⟨T, hT⟩, ⟨ζ, hζ⟩), rfl⟩
  rw [← mul_norm_complexPairing_tsum_smul S χ₁.tsupport_subset (by positivity) hsum] at hbadle
  exact Seminorm.mul_norm_add_le_smul_add_apply _ _ u (by positivity) hK₀
    (hgoodle.trans_eq (by rw [hK₀def]; ring)) hbadle

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace D] [BorelSpace D] in
include hV hW in
/-- *The cutoffs at a point.* Around a point {lean}`p₀` of {lean}`W` over which no direction of the
closed cone {lean}`Λ` lies in $`\Gamma_1 \boxtimes \Gamma_2`, there are a neighbourhood $`G` of
{lean}`p₀` and a product cutoff $`\chi (x, y) = \chi_1 x \chi_2 y` equal to one on $`G`, with the
cone data of {name}`exists_cone_data` holding over the supports of $`\chi_1` and $`\chi_2`. -/
private theorem exists_nhds_cutoff {Γ₂ : Set (D × D)}
    (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((O : Set D) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    {p₀ : WithLp 2 (E × D)} (hp₀ : p₀ ∈ W) {Λ : Set (WithLp 2 (E × D))} (hΛ : IsClosed Λ)
    (hΛc : ∀ t : ℝ, 0 < t → ∀ ζ ∈ Λ, t • ζ ∈ Λ) (hΛΓ : ∀ ζ ∈ Λ, (p₀, ζ) ∉ tensorCone Γ₁ Γ₂) :
    ∃ G ∈ 𝓝 p₀, ∃ (χ₁ : 𝓓(Ω, ℂ)) (χ₂ : 𝓓(O, ℂ)) (χ : 𝓓(W, ℂ)),
      (∀ p, χ p = χ₁ p.fst * χ₂ p.snd) ∧ EqOn (χ : WithLp 2 (E × D) → ℂ) 1 G ∧
      ∃ (A₁ : Set E) (A₂ : Set D), IsClosed A₁ ∧ (∀ t : ℝ, 0 < t → ∀ a ∈ A₁, t • a ∈ A₁) ∧
        IsClosed A₂ ∧ (∀ t : ℝ, 0 < t → ∀ a ∈ A₂, t • a ∈ A₂) ∧
        Disjoint (tsupport χ₁ ×ˢ A₁) Γ₁ ∧ Disjoint (tsupport χ₂ ×ˢ A₂) Γ₂ ∧
        ∃ c > 0, ∃ κ > 0, κ ≤ 1 ∧ ∀ ζ ∈ Λ, ∀ n,
          offRegions A₁ A₂ c n → κ * (‖ζ‖ + ‖n‖) ≤ ‖ζ - n‖ := by
  have hp₀' : p₀.fst ∈ Ω ∧ p₀.snd ∈ O := by simpa [hV] using hW hp₀
  obtain ⟨U₁, hU₁, U₂, hU₂, A₁, A₂, hA₁, hA₁c, hA₂, hA₂c, hU₁Γ, hU₂Γ, c, hc, κ, hκ, hκ1, hsep⟩ :=
    exists_cone_data hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hp₀' hΛ hΛc hΛΓ
  obtain ⟨B₁, hB₁, B₂, hB₂, hprod⟩ := exists_nhds_prod_cutoff (Ω := Ω) (O := O) hp₀
  obtain ⟨χ₁, G₁, hG₁, hpG₁, hχ₁1, hχ₁s⟩ :=
    exists_eqOn_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) (inter_mem hU₁ hB₁) hp₀'.1
  obtain ⟨χ₂, G₂, hG₂, hpG₂, hχ₂1, hχ₂s⟩ :=
    exists_eqOn_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) (inter_mem hU₂ hB₂) hp₀'.2
  obtain ⟨χ, hχ, -⟩ := hprod χ₁ χ₂ (hχ₁s.trans inter_subset_right)
    (hχ₂s.trans inter_subset_right)
  refine ⟨WithLp.fst ⁻¹' G₁ ∩ WithLp.snd ⁻¹' G₂, ?_, χ₁, χ₂, χ, hχ, fun p hp ↦ ?_, A₁, A₂, hA₁,
    hA₁c, hA₂, hA₂c, hU₁Γ.mono_left (prod_mono (hχ₁s.trans inter_subset_left) subset_rfl),
    hU₂Γ.mono_left (prod_mono (hχ₂s.trans inter_subset_left) subset_rfl), c, hc, κ, hκ, hκ1,
    hsep⟩
  · exact ((hG₁.preimage (by fun_prop)).inter (hG₂.preimage (by fun_prop))).mem_nhds ⟨hpG₁, hpG₂⟩
  · rw [hχ, hχ₁1 hp.1, hχ₂1 hp.2]
    simp

/-- *The seminorms of the tensor product near a point.* Around a point {lean}`p₀` of {lean}`W` over
which no direction of the closed cone {lean}`Λ` lies in $`\Gamma_1 \boxtimes \Gamma_2`, every cutoff
$`\varphi` supported close enough to {lean}`p₀` gives the estimate
$`(1 + \|\zeta\|)^N \|(S \otimes v) (\varphi e_{\zeta})\| \le p S` for $`\zeta \in \Lambda`, $`v` in
a bounded set {lean}`B` of $`\mathcal{D}'_{\Gamma_2}(O)`, and one continuous seminorm $`p` of
$`\mathcal{D}'_{\Gamma_1}(\Omega)`. -/
private theorem exists_nhds_forall_seminorm_localFourier_tensorProduct_le {Γ₂ : Set (D × D)}
    (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((O : Set D) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    {B : Set (WaveFrontSpace O Γ₂)}
    (hB₁ : ∀ φ : 𝓓(O, ℝ),
      BddAbove ((fun T : 𝓓'(O, ℂ) ↦ ‖T φ‖) '' (WaveFrontSpace.toDistribution '' B)))
    (hB₂ : ∀ j : WaveFrontSeminormIndex O Γ₂, BddAbove (WaveFrontSpace.seminorm j '' B))
    {p₀ : WithLp 2 (E × D)} (hp₀ : p₀ ∈ W) {Λ : Set (WithLp 2 (E × D))} (hΛ : IsClosed Λ)
    (hΛc : ∀ t : ℝ, 0 < t → ∀ ζ ∈ Λ, t • ζ ∈ Λ) (hΛΓ : ∀ ζ ∈ Λ, (p₀, ζ) ∉ tensorCone Γ₁ Γ₂)
    (N : ℕ) :
    ∃ G ∈ 𝓝 p₀, ∀ φ : 𝓓(W, ℂ), tsupport φ ⊆ G →
      ∃ p : Seminorm ℂ (WaveFrontSpace Ω Γ₁), Continuous p ∧ ∀ u : WaveFrontSpace Ω Γ₁,
        ∀ v ∈ B, ∀ ζ ∈ Λ, (1 + ‖ζ‖) ^ N * ‖(transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hW
          (u.toDistribution.tensorProduct v.toDistribution hV.subset)).localFourier φ ζ‖ ≤ p u := by
  obtain ⟨G, hG, χ₁, χ₂, χ, hχ, hχG, A₁, A₂, hA₁, hA₁c, hA₂, hA₂c, hχ₁Γ, hχ₂Γ, c, hc, κ, hκ, hκ1,
    hsep⟩ := exists_nhds_cutoff hV hW hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hp₀ hΛ hΛc hΛΓ
  refine ⟨G, hG, fun φ hφ ↦ ?_⟩
  obtain ⟨p, hp, hpB⟩ := exists_seminorm_localFourier_tensorProduct_le_of_cutoff hV hW hχ hA₁
    hA₁c hχ₁Γ (exists_norm_localFourier_le_of_bddAbove hB₁ χ₂)
    (WaveFrontSpace.exists_forall_one_add_norm_pow_mul_norm_localFourier_le_of_bddAbove hB₂ hA₂
      hA₂c hχ₂Γ)
    hc hκ hκ1 hsep (fun p hp ↦ hχG (hφ (subset_tsupport _ hp))) N
  exact ⟨p, hp, fun u v hv ↦ hpB u _ ⟨v, hv, rfl⟩⟩

/-- *The seminorms of the tensor product.* For the data $`(\varphi, \Lambda, N)` of a seminorm of
$`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(W)` and a bounded set {lean}`B` of
$`\mathcal{D}'_{\Gamma_2}(O)`, the estimate
$`(1 + \|\zeta\|)^N \|(S \otimes v) (\varphi e_{\zeta})\| \le p S` holds on $`\Lambda` for all
$`v \in B` and one continuous seminorm $`p` of $`\mathcal{D}'_{\Gamma_1}(\Omega)`: cut $`\varphi`
into pieces supported near single points with a partition of unity, and apply
{name}`exists_nhds_forall_seminorm_localFourier_tensorProduct_le`. -/
private theorem exists_seminorm_localFourier_tensorProduct_le {Γ₂ : Set (D × D)}
    (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((O : Set D) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    {B : Set (WaveFrontSpace O Γ₂)}
    (hB₁ : ∀ φ : 𝓓(O, ℝ),
      BddAbove ((fun T : 𝓓'(O, ℂ) ↦ ‖T φ‖) '' (WaveFrontSpace.toDistribution '' B)))
    (hB₂ : ∀ j : WaveFrontSeminormIndex O Γ₂, BddAbove (WaveFrontSpace.seminorm j '' B))
    (j : WaveFrontSeminormIndex W (tensorCone Γ₁ Γ₂)) :
    ∃ p : Seminorm ℂ (WaveFrontSpace Ω Γ₁), Continuous p ∧ ∀ u : WaveFrontSpace Ω Γ₁, ∀ v ∈ B,
      ∀ ζ ∈ j.cone, (1 + ‖ζ‖) ^ j.order * ‖(transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hW
        (u.toDistribution.tensorProduct v.toDistribution hV.subset)).localFourier j.cutoff ζ‖ ≤
          p u := by
  have hloc (p₀ : tsupport j.cutoff) := exists_nhds_forall_seminorm_localFourier_tensorProduct_le
    hV hW hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hB₁ hB₂ (j.cutoff.tsupport_subset p₀.property)
    j.isClosed_cone j.smul_mem_cone
    (fun ζ hζ hmem ↦ disjoint_left.1 j.disjoint (mk_mem_prod p₀.property hζ) hmem)
    j.order
  choose G hG hGφ using hloc
  obtain ⟨s, ψ, hψ, hsum, -⟩ := j.cutoff.exists_sum_subordinate (fun p₀ ↦ interior (G p₀))
    (fun _ ↦ isOpen_interior)
    fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, mem_interior_iff_mem_nhds.2 (hG ⟨p, hp⟩)⟩
  choose P hP hPle using fun i : s ↦ hGφ i (ψ i) ((hψ i).trans interior_subset)
  refine ⟨∑ i, P i, Seminorm.continuous_finsetSum fun i _ ↦ hP i, fun u v hv ζ hζ ↦ ?_⟩
  -- The sum of the seminorms is evaluated termwise.
  have hcoe : (∑ i, P i) u = ∑ i, P i u := by
    rw [← FunLike.coeAddMonoidHom_apply]
    simp [map_sum, Finset.sum_apply]
  rw [hcoe]
  have hR : (transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hW
      (u.toDistribution.tensorProduct v.toDistribution hV.subset)).localFourier j.cutoff ζ =
        ∑ i, (transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hW
          (u.toDistribution.tensorProduct v.toDistribution hV.subset)).localFourier (ψ i) ζ := by
    rw [← localFourier_sum_cutoff, hsum]
  rw [hR]
  · calc (1 + ‖ζ‖) ^ j.order * ‖∑ i, (transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hW
          (u.toDistribution.tensorProduct v.toDistribution hV.subset)).localFourier (ψ i) ζ‖
        ≤ ∑ i, (1 + ‖ζ‖) ^ j.order * ‖(transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hW
          (u.toDistribution.tensorProduct v.toDistribution hV.subset)).localFourier (ψ i) ζ‖ := by
          rw [← Finset.mul_sum]
          gcongr
          exact norm_sum_le _ _
      _ ≤ ∑ i, P i u := Finset.sum_le_sum fun i _ ↦ hPle i u v hv ζ hζ

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace D] [BorelSpace D] in
/-- *The tensor product on a compact set of test functions.* For a compact set {lean}`Q` of real
test functions on {lean}`W` and a bounded set {lean}`B` of $`\mathcal{D}'_{\Gamma_2}(O)`, the values
$`(S \otimes v) \psi`, for $`\psi \in Q` and $`v \in B`, are bounded by one continuous seminorm of
$`S \in \mathcal{D}'_{\Gamma_1}(\Omega)`. They are the values of $`S` on the partial pairings of
$`v` with the members of {lean}`Q`, which are supported in one compact set and, since {lean}`B` has
a uniform finite order (Banach–Steinhaus), form a bounded set there. -/
private theorem exists_seminorm_tensorProduct_apply_le {Γ₂ : Set (D × D)}
    {B : Set (WaveFrontSpace O Γ₂)}
    (hB : ∀ φ : 𝓓(O, ℝ),
      BddAbove ((fun T : 𝓓'(O, ℂ) ↦ ‖T φ‖) '' (WaveFrontSpace.toDistribution '' B)))
    {Q : Set 𝓓(W, ℝ)} (hQ : IsCompact Q) :
    ∃ p : Seminorm ℂ (WaveFrontSpace Ω Γ₁), Continuous p ∧ ∀ u : WaveFrontSpace Ω Γ₁, ∀ v ∈ B,
      ∀ ψ ∈ Q, ‖transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hW
        (u.toDistribution.tensorProduct v.toDistribution hV.subset) ψ‖ ≤ p u := by
  set τ : 𝓓(W, ℝ) →L[ℝ] 𝓓(V, ℝ) :=
    (prodContinuousLinearEquiv 2 ℝ E D).transportTestFunction ℝ hW
  -- The transported test functions are supported in one compact set `K ⊆ V`.
  have hQ' : IsCompact (τ '' Q) := hQ.image τ.continuous
  obtain ⟨K, hKV, hQK⟩ := TestFunction.exists_compacts_forall_tsupport_subset_of_isCompact hQ'
  have hKV' (p : E × D) (hp : p ∈ K) : p.1 ∈ Ω ∧ p.2 ∈ O := by
    have h := hKV hp
    rwa [hV] at h
  let K₁ : Compacts E := K.map Prod.fst continuous_fst
  have hK₁ : (K₁ : Set E) ⊆ Ω := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hKV' p hp).1
  have hK₂ : (K.map Prod.snd continuous_snd : Set D) ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hKV' p hp).2
  -- The members of `B` have a uniform finite order `N` on the second projection of `K`.
  obtain ⟨N, C, -, hC, hT⟩ :=
    exists_forall_norm_apply_le_of_bddAbove hB hK₂
  -- The derivatives of order at most `N + k` of the members of `τ '' Q` are bounded.
  choose M hM0 hMQ using fun k ↦
    TestFunction.exists_forall_norm_iteratedFDeriv_le_of_isVonNBounded (hQ'.isVonNBounded ℝ) (N + k)
  -- The partial pairings form a bounded set of smooth functions supported in `K₁`.
  have hsupp (v : B) (ψ : τ '' Q) :
      support (v.val.toDistribution.partialPairing hV.subset ψ.val) ⊆ K₁ :=
    (subset_tsupport _).trans ((tsupport_partialPairing_subset _ _).trans
      (image_mono (hQK _ ψ.property)))
  let P (x : B × τ '' Q) : 𝓓_{K₁}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset
    (x.1.val.toDistribution.partialPairing hV.subset x.2.val).contDiff (hsupp x.1 x.2)
  have hPb : Bornology.IsVonNBounded ℂ (range P) := by
    rw [(ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K₁).isVonNBounded_iff_seminorm_bddAbove]
    refine fun k ↦ ⟨C * M k, ?_⟩
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine (ContDiffMapSupportedIn.seminorm_le_iff ℂ (mul_nonneg hC (hM0 k)) k _).2
      fun _ y _ ↦ ?_
    simp only [P]
    exact norm_iteratedFDeriv_partialPairing_le _ hC (hT _ ⟨x.1.val, x.1.property, rfl⟩) k _
      (hQK _ x.2.property) (hM0 k) (hMQ k _ x.2.property) y
  obtain ⟨p, hp, hpP⟩ :=
    WaveFrontSpace.exists_continuous_seminorm_norm_complexPairing_le_of_isVonNBounded
      (Γ := Γ₁) hK₁ hPb
  refine ⟨p, hp, fun u v hv ψ hψ ↦ ?_⟩
  have h := hpP u _ ⟨(⟨v, hv⟩, ⟨τ ψ, ψ, hψ, rfl⟩), rfl⟩
  have hP : ofSupportedIn hK₁ (P (⟨v, hv⟩, ⟨τ ψ, ψ, hψ, rfl⟩)) =
      v.toDistribution.partialPairing hV.subset (τ ψ) := by
    ext x
    simp [P, ContDiffMapSupportedIn.coe_of_support_subset]
  rwa [hP, ← tensorProduct_apply, ← transportCLM_apply] at h

end Lattice

/-! ### Swapping the factors of a product -/

section Swap

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D]
  [NormedSpace ℝ D]

private theorem mapsTo_comap_withLpProdComm {V : Opens (E × D)} {W : Opens (WithLp 2 (E × D))}
    (hW : MapsTo (prodContinuousLinearEquiv 2 ℝ E D) W V) :
    MapsTo (prodContinuousLinearEquiv 2 ℝ D E)
      (Opens.comap (ContinuousMap.ofClass (LinearIsometryEquiv.withLpProdComm 2 ℝ D E)) W :
        Set (WithLp 2 (D × E)))
      (Opens.comap ContinuousMap.prodSwap V : Set (D × E)) := by
  intro p hp
  -- Both memberships are that of the swapped point.
  simpa using hW hp

private theorem mapsTo_withLpProdComm_comap (W : Opens (WithLp 2 (E × D))) :
    MapsTo (LinearIsometryEquiv.withLpProdComm 2 ℝ E D).toContinuousLinearEquiv W
      (Opens.comap (ContinuousMap.ofClass (LinearIsometryEquiv.withLpProdComm 2 ℝ D E)) W :
        Set (WithLp 2 (D × E))) := by
  intro p hp
  -- The swap of `D × E` inverts the swap of `E × D`.
  simpa [← WithLp.ofLp_fst, ← WithLp.ofLp_snd] using hp

private theorem mapsTo_withLpProdComm_symm_comap (W : Opens (WithLp 2 (E × D))) :
    MapsTo (LinearIsometryEquiv.withLpProdComm 2 ℝ E D).toContinuousLinearEquiv.symm
      (Opens.comap (ContinuousMap.ofClass (LinearIsometryEquiv.withLpProdComm 2 ℝ D E)) W :
        Set (WithLp 2 (D × E))) W := by
  intro p hp
  -- The inverse of the swap of `E × D` is the swap of `D × E`.
  simpa using hp

end Swap

/-! ### The tensor product as a continuous linear map -/

namespace WaveFrontSpace

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  {Ω : Opens E} {O : Opens D} {V : Opens (E × D)} {W : Opens (WithLp 2 (E × D))}
  (hV : (V : Set (E × D)) = (Ω : Set E) ×ˢ (O : Set D))
  (hW : MapsTo (prodContinuousLinearEquiv 2 ℝ E D) W V) {Γ₁ : Set (E × E)} {Γ₂ : Set (D × D)}

/-- The tensor product $`u \mapsto u \otimes v` with a fixed $`v \in \mathcal{D}'_{\Gamma_2}(O)`, as
a linear map $`\mathcal{D}'_{\Gamma_1}(\Omega) \to \mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(W)`,
before its continuity is proved. -/
private def tensorProductRightₗ (v : WaveFrontSpace O Γ₂) :
    WaveFrontSpace Ω Γ₁ →ₗ[ℂ] WaveFrontSpace W (tensorCone Γ₁ Γ₂) where
  toFun u := mk (Distribution.transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hW
      (u.toDistribution.tensorProduct v.toDistribution hV.subset))
    (waveFrontSet_transportCLM_tensorProduct_subset_tensorCone _ _ hV hW
      u.waveFrontSet_toDistribution_subset v.waveFrontSet_toDistribution_subset)
  map_add' u v := ext (by simp)
  map_smul' c u := ext <| by
    ext φ
    simp [Distribution.transportCLM_apply]

private theorem toDistribution_tensorProductRightₗ (v : WaveFrontSpace O Γ₂)
    (u : WaveFrontSpace Ω Γ₁) :
    (tensorProductRightₗ hV hW v u).toDistribution = Distribution.transportCLM
      (prodContinuousLinearEquiv 2 ℝ E D) hW (u.toDistribution.tensorProduct v.toDistribution
        hV.subset) :=
  toDistribution_mk _ _

/-- *Continuity of the tensor product in the normal topology.* Let {lean}`Γ₁` and {lean}`Γ₂` be
cones of nonzero covectors over {lean}`Ω` and {lean}`O`, closed in
$`\Omega \times (E \setminus \{0\})` and $`O \times (D \setminus \{0\})`. For a fixed
$`v \in \mathcal{D}'_{\Gamma_2}(O)`, the tensor product $`u \mapsto u \otimes v`, transported to the
Euclidean product $`W \subseteq` {lean}`WithLp 2 (E × D)`, is a continuous linear map from
$`\mathcal{D}'_{\Gamma_1}(\Omega)` to $`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(W)`, where
$`\Gamma_1 \boxtimes \Gamma_2` ({name}`TauCeti.tensorCone`) consists of the nonzero covectors
$`((x, y), (\xi, \eta))` with $`\xi = 0` or $`(x, \xi) \in \Gamma_1`, and $`\eta = 0` or
$`(y, \eta) \in \Gamma_2` (Brouder, Dang and Hélein, Theorem 4.6, continuity in the first variable).
-/
def tensorProductRightCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((O : Set D) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (v : WaveFrontSpace O Γ₂) :
    WaveFrontSpace Ω Γ₁ →L[ℂ] WaveFrontSpace W (tensorCone Γ₁ Γ₂) :=
  ⟨tensorProductRightₗ hV hW v, by
    borelize E D
    refine continuous_linearMap_of_le _ ?_ fun j ↦ ?_
    · -- Continuity into `𝓓'(W)`: the values on a compact set of test functions.
      refine continuous_of_tendsto_nhds_zero (toDistribution ∘ₗ tensorProductRightₗ hV hW v) ?_
      refine CompactConvergenceCLM.hasBasis_nhds_zero.tendsto_right_iff.2 fun ⟨Q, V'⟩ ⟨hQ, hV'⟩ ↦ ?_
      obtain ⟨r, hr, hrV'⟩ := Metric.mem_nhds_iff.1 hV'
      obtain ⟨p, hp, hpQ⟩ := exists_seminorm_tensorProduct_apply_le hV hW (Γ₁ := Γ₁)
        (B := {v}) (fun φ ↦ by simp) hQ
      filter_upwards [(hp.tendsto' 0 0 (map_zero p)) (Iio_mem_nhds hr)] with u hu ψ hψ
      rw [LinearMap.coe_comp, Function.comp_apply, toDistribution_tensorProductRightₗ]
      exact hrV' (mem_ball_zero_iff.2 ((hpQ u v rfl ψ hψ).trans_lt hu))
    · -- The seminorms of the target.
      obtain ⟨p, hp, hpj⟩ := exists_seminorm_localFourier_tensorProduct_le hV hW hΓ₁ hcone₁ hΓ₁0
        hΓ₂ hcone₂ hΓ₂0 (B := {v}) (fun φ ↦ by simp) (fun j ↦ by simp) j
      refine ⟨p, hp, fun u ↦ seminorm_le_bound j _ (apply_nonneg _ _) fun ζ hζ ↦ ?_⟩
      simpa only [toDistribution_tensorProductRightₗ] using hpj u v rfl ζ hζ⟩

@[simp]
theorem toDistribution_tensorProductRightCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((O : Set D) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (v : WaveFrontSpace O Γ₂) (u : WaveFrontSpace Ω Γ₁) :
    (tensorProductRightCLM hV hW hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u).toDistribution =
      Distribution.transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hW
        (u.toDistribution.tensorProduct v.toDistribution hV.subset) :=
  toDistribution_tensorProductRightₗ hV hW v u

/-! ### Continuity in the second variable -/

/-- *Continuity of the tensor product in the normal topology, second variable.* Let {lean}`Γ₁` and
{lean}`Γ₂` be cones of nonzero covectors over {lean}`Ω` and {lean}`O`, closed in
$`\Omega \times (E \setminus \{0\})` and $`O \times (D \setminus \{0\})`. For a fixed
$`u \in \mathcal{D}'_{\Gamma_1}(\Omega)`, the tensor product $`v \mapsto u \otimes v`, transported
to the Euclidean product $`W \subseteq` {lean}`WithLp 2 (E × D)`, is a continuous linear map from
$`\mathcal{D}'_{\Gamma_2}(O)` to $`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(W)` (Brouder, Dang and
Hélein, Theorem 4.6, continuity in the second variable). Together with
{name}`TauCeti.WaveFrontSpace.tensorProductRightCLM`, the tensor product is separately continuous
({forward}`TauCeti.WaveFrontSpace.tensorProductLeftCLM_apply`). -/
def tensorProductLeftCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((O : Set D) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (u : WaveFrontSpace Ω Γ₁) :
    WaveFrontSpace O Γ₂ →L[ℂ] WaveFrontSpace W (tensorCone Γ₁ Γ₂) :=
  -- `u ⊗ v` is the transport of `v ⊗ u` along the swap of the factors.
  (inclusionCLM (preimage_withLpProdComm_tensorCone Γ₁ Γ₂).subset).comp <|
    (transportCLM (LinearIsometryEquiv.withLpProdComm 2 ℝ E D) (mapsTo_withLpProdComm_comap W)
      (mapsTo_withLpProdComm_symm_comap W)).comp <|
    tensorProductRightCLM (Opens.coe_comap_prodSwap hV) (mapsTo_comap_withLpProdComm hW) hΓ₂ hcone₂
      hΓ₂0 hΓ₁ hcone₁ hΓ₁0 u

@[simp]
theorem toDistribution_tensorProductLeftCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((O : Set D) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (u : WaveFrontSpace Ω Γ₁) (v : WaveFrontSpace O Γ₂) :
    (tensorProductLeftCLM hV hW hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v).toDistribution =
      Distribution.transportCLM (prodContinuousLinearEquiv 2 ℝ E D) hW
        (u.toDistribution.tensorProduct v.toDistribution hV.subset) := by
  simp only [tensorProductLeftCLM, ContinuousLinearMap.comp_apply, toDistribution_inclusionCLM,
    toDistribution_transportCLM, toDistribution_tensorProductRightCLM]
  exact Distribution.transportCLM_withLpProdComm_transportCLM_tensorProduct _ _ hV hW
    (Opens.coe_comap_prodSwap hV) (mapsTo_comap_withLpProdComm hW) (mapsTo_withLpProdComm_comap W)

/-- The factorisation of {name}`TauCeti.WaveFrontSpace.tensorProductLeftCLM`:
$`v \mapsto u \otimes v` is {name}`TauCeti.WaveFrontSpace.tensorProductRightCLM` for the exchanged
factors, followed by the transport along the swap of the factors. -/
private theorem tensorProductLeftCLM_eq_comp (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((O : Set D) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (u : WaveFrontSpace Ω Γ₁) :
    tensorProductLeftCLM hV hW hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u =
      (inclusionCLM (preimage_withLpProdComm_tensorCone Γ₁ Γ₂).subset).comp
        ((transportCLM (LinearIsometryEquiv.withLpProdComm 2 ℝ E D) (mapsTo_withLpProdComm_comap W)
          (mapsTo_withLpProdComm_symm_comap W)).comp
          (tensorProductRightCLM (Opens.coe_comap_prodSwap hV) (mapsTo_comap_withLpProdComm hW) hΓ₂
            hcone₂ hΓ₂0 hΓ₁ hcone₁ hΓ₁0 u)) := by
  rw [tensorProductLeftCLM]

/-- The tensor product $`u \otimes v` is the same whether it is regarded as continuous in {lean}`u`
({name}`TauCeti.WaveFrontSpace.tensorProductRightCLM`) or in {lean}`v`
({name}`TauCeti.WaveFrontSpace.tensorProductLeftCLM`). -/
theorem tensorProductLeftCLM_apply (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((O : Set D) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (u : WaveFrontSpace Ω Γ₁) (v : WaveFrontSpace O Γ₂) :
    tensorProductLeftCLM hV hW hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v =
      tensorProductRightCLM hV hW hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u :=
  ext (by rw [toDistribution_tensorProductLeftCLM, toDistribution_tensorProductRightCLM])

/-! ### Hypocontinuity -/

/-- The tensor product $`u \mapsto (v \mapsto u \otimes v)` as a linear map into the continuous
linear maps, before its continuity is proved. -/
private def tensorProductLeftₗ (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((O : Set D) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0) :
    WaveFrontSpace Ω Γ₁ →ₗ[ℂ] WaveFrontSpace O Γ₂ →L[ℂ] WaveFrontSpace W (tensorCone Γ₁ Γ₂) where
  toFun := tensorProductLeftCLM hV hW hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
  map_add' u u' := by
    ext v : 1
    simp only [add_apply, tensorProductLeftCLM_apply, map_add]
  map_smul' c u := by
    ext v : 1
    simp only [smul_apply, tensorProductLeftCLM_apply, map_smul,
      RingHom.id_apply]

/-- *Hypocontinuity of the tensor product in the normal topology, first variable.* Under the
hypotheses of {name}`TauCeti.WaveFrontSpace.tensorProductRightCLM`, the map
$`u \mapsto (v \mapsto u \otimes v)` ({name}`TauCeti.WaveFrontSpace.tensorProductLeftCLM`) is
continuous from $`\mathcal{D}'_{\Gamma_1}(\Omega)` to the continuous linear maps
($`\mathbb{C}`-linear) from $`\mathcal{D}'_{\Gamma_2}(O)` to
$`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(W)` with the topology of uniform convergence on bounded
sets: as $`u` tends to $`0`, $`u \otimes v` tends to $`0` uniformly for $`v` in a bounded set of
$`\mathcal{D}'_{\Gamma_2}(O)` (Brouder, Dang and Hélein, Theorem 4.6). -/
theorem continuous_tensorProductLeftCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((O : Set D) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0) :
    Continuous (tensorProductLeftCLM hV hW hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0) := by
  borelize E D
  refine continuous_of_forall_isVonNBounded_le
    (tensorProductLeftₗ hV hW hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0) (fun S hS Q hQ ↦ ?_)
    fun S hS j ↦ ?_
  · -- The values on a compact set of test functions, uniformly over the bounded set `S`.
    obtain ⟨p, hp, hpQ⟩ := exists_seminorm_tensorProduct_apply_le hV hW (Γ₁ := Γ₁)
      (bddAbove_image_norm_apply hS) hQ
    refine ⟨p, hp, fun u v hv ψ hψ ↦ ?_⟩
    simpa [tensorProductLeftₗ] using hpQ u v hv ψ hψ
  · -- The seminorms of the target, uniformly over the bounded set `S`.
    obtain ⟨p, hp, hpj⟩ := exists_seminorm_localFourier_tensorProduct_le hV hW hΓ₁ hcone₁ hΓ₁0
      hΓ₂ hcone₂ hΓ₂0 (bddAbove_image_norm_apply hS)
      (fun i ↦ hS.bddAbove_image_seminorm (continuous_seminorm i)) j
    refine ⟨p, hp, fun u v hv ↦ seminorm_le_bound j _ (apply_nonneg _ _) fun ζ hζ ↦ ?_⟩
    simpa [tensorProductLeftₗ] using hpj u v hv ζ hζ

/-- *Hypocontinuity of the tensor product in the normal topology, second variable.* Under the
hypotheses of {name}`TauCeti.WaveFrontSpace.tensorProductRightCLM`, the map
$`v \mapsto (u \mapsto u \otimes v)` ({name}`TauCeti.WaveFrontSpace.tensorProductRightCLM`) is
continuous from $`\mathcal{D}'_{\Gamma_2}(O)` to the continuous linear maps ($`\mathbb{C}`-linear)
from $`\mathcal{D}'_{\Gamma_1}(\Omega)` to $`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(W)` with the
topology of uniform convergence on bounded sets: as $`v` tends to $`0`, $`u \otimes v` tends to $`0`
uniformly for $`u` in a bounded set of $`\mathcal{D}'_{\Gamma_1}(\Omega)`. Together with
{name}`TauCeti.WaveFrontSpace.continuous_tensorProductLeftCLM`, the tensor product is hypocontinuous
(Brouder, Dang and Hélein, Theorem 4.6). -/
theorem continuous_tensorProductRightCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((O : Set D) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0) :
    Continuous (tensorProductRightCLM hV hW hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0) := by
  -- `· ⊗ v` is the transport along the swap of the factors of `v ⊗ ·`.
  set L := (inclusionCLM (preimage_withLpProdComm_tensorCone Γ₁ Γ₂).subset).comp
    (transportCLM (LinearIsometryEquiv.withLpProdComm 2 ℝ E D) (mapsTo_withLpProdComm_comap W)
      (mapsTo_withLpProdComm_symm_comap W))
  refine ((ContinuousLinearMap.postcomp (WaveFrontSpace Ω Γ₁) L).continuous.comp
    (continuous_tensorProductLeftCLM (Opens.coe_comap_prodSwap hV) (mapsTo_comap_withLpProdComm hW)
      hΓ₂ hcone₂ hΓ₂0 hΓ₁ hcone₁ hΓ₁0)).congr fun v ↦ ?_
  -- Both sides are `u ⊗ v`, by `tensorProductLeftCLM_apply` for the original and the exchanged
  -- roles of the factors, and the factorisation `tensorProductLeftCLM_eq_comp`.
  ext u : 1
  rw [Function.comp_apply, ContinuousLinearMap.postcomp_apply, ContinuousLinearMap.comp_apply,
    tensorProductLeftCLM_apply, ← tensorProductLeftCLM_apply hV hW hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0,
    tensorProductLeftCLM_eq_comp]
  simp only [L, ContinuousLinearMap.comp_apply]

end WaveFrontSpace

end TauCeti
