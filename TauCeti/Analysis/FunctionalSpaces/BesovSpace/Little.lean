/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Conjugation
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.One
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Schwartz
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Delta
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# The little Besov spaces

Schwartz functions lie in every inhomogeneous Besov space $`B^s_{p,q}`, $`q \ne 0`
({name}`SchwartzMap.memBesov`, with the inclusion {name}`SchwartzMap.toBesovSpaceCLM`). Their
closure in $`B^s_{p,\infty}` is the *little Besov space* $`b^s_{p,\infty}`
({forward}`TauCeti.BesovSpace.littleBesov` as a closed $`\mathbb{C}`-submodule of
$`B^s_{p,\infty}(E, F)`, and {forward}`TemperedDistribution.MemLittleBesov` as an unbundled
predicate on $`\mathcal{S}'(E, F)`); at $`p = \infty` it is the little Hölder–Zygmund space $`c^s`,
the closure of the Schwartz functions in $`\mathcal{C}^s = B^s_{\infty,\infty}`.

A general element of $`B^s_{p,\infty}` only has bounded weighted blocks $`2^{js} \|\Delta_j u\|_p`;
the elements of $`b^s_{p,\infty}` are characterised through their Littlewood–Paley blocks
$`\Delta_j u` ({forward}`TauCeti.BesovSpace.mem_littleBesov_iff`): $`u \in b^s_{p,\infty}` exactly
when

* the weighted blocks vanish at high frequency, $`2^{js} \|\Delta_j u\|_p \to 0`, and
* every block $`\Delta_j u` lies in the $`L^p` closure of the Schwartz functions.

For $`p < \infty` the Schwartz functions are dense in $`L^p`, so the second condition is automatic:
$`b^s_{p,\infty}` is cut out by the decay of the weighted blocks alone
({forward}`TauCeti.BesovSpace.mem_littleBesov_iff_tendsto`), equivalently by norm convergence of the
dyadic partial sums $`S_N u \to u`
({forward}`TauCeti.BesovSpace.mem_littleBesov_iff_tendsto_partialSumCLM`), contains the
Bessel-potential space $`H^{s,p}` ({forward}`BesselPotentialSpace.toBesovSpace_mem_littleBesov`),
and equals the closure in $`B^s_{p,\infty}` of any higher-regularity space $`B^{s'}_{p,q}` with
$`s < s'` ({forward}`TauCeti.BesovSpace.littleBesov_eq_closure_range_inclusionOfLT`). At
$`p = \infty` the $`L^{\infty}` closure of the Schwartz functions consists of the classes of the
continuous functions vanishing at infinity, and the second condition is not automatic: the constant
function $`1` has $`\Delta_j 1 = 0` for $`j \ge 1`, but its block $`\Delta_0 1 = 1` does not vanish
at infinity, so $`1 \notin c^s` in positive dimension
({forward}`TauCeti.BesovSpace.one_notMem_littleBesov`).

Because $`b^s_{p,\infty}` is the closure of compactly supported smooth functions for _all_
$`1 \le p \le \infty` (including $`p = \infty`), any continuous semilinear operator between spaces
$`B^s_{p,\infty}` (possibly over different base spaces) that maps compactly supported Schwartz
functions into the target little Besov space preserves $`b^s_{p,\infty}`
({forward}`TauCeti.BesovSpace.map_mem_littleBesov_of_hasCompactSupport`). In particular, across the
full range $`1 \le p \le \infty`:

* compactly supported smooth functions are dense in $`b^s_{p,\infty}(E, F)`, and continuous
  semilinear maps out of $`b^s_{p,\infty}(E, F)` are determined by their values on (compactly
  supported) Schwartz functions ({forward}`SchwartzMap.denseRange_toLittleBesovCLM`,
  {forward}`TauCeti.BesovSpace.littleBesov_continuousLinearMap_ext`);
* $`b^s_{p,\infty}` is independent of the Littlewood–Paley bump $`\varphi` up to Banach-space
  isomorphism ({forward}`TauCeti.BesovSpace.littleBesovBumpEquiv`), and is preserved by dyadic
  partial sums ({forward}`TauCeti.BesovSpace.partialSumCLM_mem_littleBesov_of_mem`), the Besov and
  Bernstein inclusions, fiberwise continuous linear maps
  ({forward}`TauCeti.BesovSpace.postcomp_mem_littleBesov`,
  {forward}`TauCeti.BesovSpace.littleBesovPostcompEquiv`) and conjugate-linear maps such as complex
  conjugation ({forward}`TemperedDistribution.MemLittleBesov.conjPostcompCLM`), Fourier multipliers
  and Bessel-potential lifting ({forward}`TauCeti.BesovSpace.fourierMultiplierCLM_mem_littleBesov`,
  {forward}`TauCeti.BesovSpace.littleBesovBesselPotentialEquiv`), and multiplication by smooth
  functions of temperate growth with bounded derivatives up to order $`\lfloor|s|\rfloor_+ + 1`
  ({forward}`TauCeti.BesovSpace.smulLeftCLM_mem_littleBesov`);
* in positive dimension $`n \ge 1`, the Dirac mass satisfies
  $`\delta_0 \in b^s_{p,\infty} \leftrightarrow s < -n (1 - 1/p)`
  ({forward}`TemperedDistribution.memLittleBesov_delta_zero_iff`), failing at the critical
  regularity $`s = -n(1 - 1/p)` where $`\delta_0 \in B^s_{p,\infty}`; hence for every
  $`s \in \mathbb{R}`, $`1 \le p \le \infty` and nontrivial $`F`, $`b^s_{p,\infty}(E, F)` is a
  proper closed subspace of $`B^s_{p,\infty}(E, F)`
  ({forward}`TauCeti.BesovSpace.littleBesov_ne_top`) and $`\mathcal{S}(E, F)` is not dense in
  $`B^s_{p,\infty}(E, F)` ({forward}`SchwartzMap.not_denseRange_toBesovSpaceCLM_top`).

## Main declarations

* {forward}`TauCeti.BesovSpace.littleBesov` and {forward}`TemperedDistribution.MemLittleBesov`: the
  little Besov space $`b^s_{p,\infty}` as a closed $`\mathbb{C}`-submodule of $`B^s_{p,\infty}`
  ({forward}`TauCeti.BesovSpace.isClosed_littleBesov`, {name}`CompleteSpace`) and as an unbundled
  predicate on $`\mathcal{S}'(E, F)`.
* {forward}`TauCeti.BesovSpace.mem_littleBesov_iff`,
  {forward}`TauCeti.BesovSpace.mem_littleBesov_iff_tendsto`,
  {forward}`TauCeti.BesovSpace.mem_littleBesov_iff_tendsto_partialSumCLM`,
  {forward}`BesselPotentialSpace.toBesovSpace_mem_littleBesov`, and
  {forward}`TauCeti.BesovSpace.littleBesov_eq_closure_range_inclusionOfLT`: characterizations by
  blocks, dyadic partial sums, Sobolev embeddings, and higher-regularity Besov closures.
* {forward}`TauCeti.BesovSpace.le_norm_sub_of_frequently_le`: if the weighted blocks of $`u` are at
  least $`c` infinitely often, $`u` is at distance at least $`c` from every element whose weighted
  blocks vanish at high frequency, in particular from $`b^s_{p,\infty}`.
* {forward}`TauCeti.BesovSpace.mem_littleBesov_of_toDistr_eq`: an $`L^p` limit of Schwartz functions
  whose blocks vanish from some index on lies in $`b^s_{p,\infty}`.
* {forward}`TauCeti.BesovSpace.block_mem_closure_of_mem_closure_range_toBesovSpaceCLM` and
  {forward}`TauCeti.BesovSpace.map_mem_closure_range_toBesovSpaceCLM`: the blocks of a limit of
  Schwartz functions in any $`B^s_{p,q}` are $`L^p` limits of Schwartz functions, and these limits
  are stable under the maps of the Besov scale that keep the tempered distribution.
* {forward}`SchwartzMap.toLittleBesovCLM`, {forward}`SchwartzMap.denseRange_toLittleBesovCLM`,
  {forward}`SchwartzMap.dense_image_toLittleBesovCLM_hasCompactSupport`, and
  {forward}`TauCeti.BesovSpace.littleBesov_continuousLinearMap_ext`: smooth and $`C_c^{\infty}`
  density in $`b^s_{p,\infty}(E, F)` ($`1 \le p \le \infty`).
* {forward}`TauCeti.BesovSpace.map_mem_littleBesov_of_hasCompactSupport`,
  {forward}`TauCeti.BesovSpace.map_mem_littleBesov_of_toBesovSpaceCLM`,
  {forward}`TauCeti.BesovSpace.partialSumCLM_mem_littleBesov_of_mem`,
  {forward}`TauCeti.BesovSpace.littleBesovBumpEquiv`,
  {forward}`TauCeti.BesovSpace.littleBesovPostcompEquiv`,
  {forward}`TauCeti.BesovSpace.fourierMultiplierCLM_mem_littleBesov`,
  {forward}`TauCeti.BesovSpace.littleBesovBesselPotentialEquiv`, and
  {forward}`TauCeti.BesovSpace.smulLeftCLM_mem_littleBesov`: invariance and Banach-space
  isomorphisms across the full range $`1 \le p \le \infty`.
* {forward}`TemperedDistribution.memLittleBesov_delta_zero_iff`,
  {forward}`TauCeti.BesovSpace.littleBesov_ne_top`, and
  {forward}`SchwartzMap.not_denseRange_toBesovSpaceCLM_top`: critical non-membership of $`\delta_0`,
  properness of $`b^s_{p,\infty}`, and non-density of $`\mathcal{S}(E, F)` in
  $`B^s_{p,\infty}(E, F)`.
* {forward}`TauCeti.BesovSpace.one_notMem_littleBesov`: the constant $`1` lies in $`\mathcal{C}^s`
  but not in $`c^s`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.7.
* J. Bergh and J. Löfström, _Interpolation Spaces: An Introduction_, Section 6.2 (Theorem 6.2.3;
  compare Theorem 3.4.2(c) for the real-interpolation closure analogue).
* H. Triebel, _Theory of Function Spaces_, Birkhäuser, 1983, Sections 2.3.2 and 2.3.3.
-/

public section

noncomputable section

open Filter Topology MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

namespace TauCeti.BesovSpace

section Submodule

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The little Besov space -/

variable (F φ s p) in
/-- The *little Besov space* $`b^s_{p,\infty}`: the closure of the Schwartz functions in
$`B^s_{p,\infty}`. At $`p = \infty` it is the little Hölder–Zygmund space $`c^s`. Its isometric
inclusion into $`B^s_{p,\infty}(E, F)` is {lean}`(littleBesov F φ s p).subtypeₗᵢ`. -/
def littleBesov : Submodule ℂ (BesovSpace F φ s p ∞) :=
  (LinearMap.range (SchwartzMap.toBesovSpaceCLM F φ s p ∞).toLinearMap).topologicalClosure

/-- The little Besov space is closed in $`B^s_{p,\infty}`. -/
instance isClosed_littleBesov : IsClosed (littleBesov F φ s p : Set (BesovSpace F φ s p ∞)) :=
  Submodule.isClosed_topologicalClosure _

/-- The little Besov space is complete, as a closed subspace of $`B^s_{p,\infty}`. -/
instance : CompleteSpace (littleBesov F φ s p) :=
  isClosed_littleBesov.completeSpace_coe

/-- As a set, the little Besov space is the closure of the image of the Schwartz functions. -/
theorem coe_littleBesov : (littleBesov F φ s p : Set (BesovSpace F φ s p ∞)) =
    closure (Set.range (SchwartzMap.toBesovSpaceCLM F φ s p ∞)) := by
  rw [littleBesov, Submodule.topologicalClosure_coe, LinearMap.coe_range,
    ContinuousLinearMap.coe_coe]

/-- *For all $`1 \le p \le \infty`, $`b^s_{p,\infty}(E, F)` is the closure of compactly supported
smooth functions in $`B^s_{p,\infty}(E, F)`.* -/
theorem littleBesov_eq_closure_image_hasCompactSupport :
    (littleBesov F φ s p : Set (BesovSpace F φ s p ∞)) =
      closure (SchwartzMap.toBesovSpaceCLM F φ s p ∞ ''
        {f : 𝓢(E, F) | HasCompactSupport (f : E → F)}) := by
  rw [closure_image_toBesovSpaceCLM_hasCompactSupport, coe_littleBesov]

/-- Schwartz functions lie in the little Besov space. -/
@[simp]
theorem toBesovSpaceCLM_mem_littleBesov (f : 𝓢(E, F)) :
    SchwartzMap.toBesovSpaceCLM F φ s p ∞ f ∈ littleBesov F φ s p :=
  Submodule.le_topologicalClosure _ ⟨f, rfl⟩

/-- *Minimality from compactly supported smooth functions.* The little Besov space is contained in
every closed subspace of $`B^s_{p,\infty}` containing the compactly supported Schwartz functions. -/
theorem littleBesov_le_of_hasCompactSupport {S : Submodule ℂ (BesovSpace F φ s p ∞)}
    (hS : IsClosed (S : Set (BesovSpace F φ s p ∞)))
    (h : ∀ f : 𝓢(E, F), HasCompactSupport (f : E → F) →
      SchwartzMap.toBesovSpaceCLM F φ s p ∞ f ∈ S) :
    littleBesov F φ s p ≤ S := by
  rw [← SetLike.coe_subset_coe, littleBesov_eq_closure_image_hasCompactSupport]
  refine closure_minimal ?_ hS
  rintro _ ⟨f, hf, rfl⟩
  exact h f hf

/-- *Minimality.* The little Besov space is contained in every closed subspace of $`B^s_{p,\infty}`
containing the Schwartz functions. -/
theorem littleBesov_le {S : Submodule ℂ (BesovSpace F φ s p ∞)}
    (hS : IsClosed (S : Set (BesovSpace F φ s p ∞)))
    (h : ∀ f : 𝓢(E, F), SchwartzMap.toBesovSpaceCLM F φ s p ∞ f ∈ S) :
    littleBesov F φ s p ≤ S :=
  littleBesov_le_of_hasCompactSupport hS fun f _ ↦ h f

/-- *The weighted blocks of an element of $`b^s_{p,\infty}` vanish at high frequency:*
$`2^{js} \|\Delta_j u\|_p \to 0`. -/
theorem tendsto_rpow_mul_norm_block_of_mem_littleBesov {u : BesovSpace F φ s p ∞}
    (hu : u ∈ littleBesov F φ s p) :
    Tendsto (fun j : ℕ ↦ 2 ^ (s * j) * ‖u.block j‖) atTop (𝓝 0) := by
  rw [← SetLike.mem_coe, coe_littleBesov] at hu
  refine closure_minimal ?_ isClosed_setOf_tendsto_rpow_mul_norm_block hu
  rintro _ ⟨f, rfl⟩
  simpa only [Set.mem_ofPred_eq, block_toBesovSpaceCLM] using
    tendsto_rpow_mul_norm_block ENNReal.one_ne_top (SchwartzMap.toBesovSpaceCLM F φ s p 1 f)

/-- *Weighted blocks that do not vanish keep a fixed distance from those that do.* If the weighted
blocks $`2^{js} \|\Delta_j v\|_p` of $`v \in B^s_{p,q}` vanish at high frequency and those of
{lean}`u` are at least {lean}`c` for infinitely many $`j`, then $`\|u - v\| \ge c`. In
$`B^s_{p,\infty}` this bounds from below the distance from {lean}`u` to the little Besov space
$`b^s_{p,\infty}` ({name}`TauCeti.BesovSpace.tendsto_rpow_mul_norm_block_of_mem_littleBesov`). -/
theorem le_norm_sub_of_frequently_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {u v : BesovSpace F φ s p q}
    {c : ℝ} (hu : ∃ᶠ j : ℕ in atTop, c ≤ 2 ^ (s * j) * ‖u.block j‖)
    (hv : Tendsto (fun j : ℕ ↦ 2 ^ (s * j) * ‖v.block j‖) atTop (𝓝 0)) : c ≤ ‖u - v‖ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨j, hcj, hvj⟩ := (hu.and_eventually (hv.eventually (gt_mem_nhds hε))).exists
  linarith [rpow_mul_norm_block_le_norm_sub_add u v j]

/-- *The blocks of a limit of Schwartz functions in $`B^s_{p,q}` are limits of Schwartz functions
in $`L^p`.* -/
theorem block_mem_closure_of_mem_closure_range_toBesovSpaceCLM {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {u : BesovSpace F φ s p q}
    (hu : u ∈ closure (Set.range (SchwartzMap.toBesovSpaceCLM F φ s p q))) (j : ℕ) :
    u.block j ∈ closure (Set.range fun f : 𝓢(E, F) ↦ f.toLp p) := by
  refine map_mem_closure (f := fun x : BesovSpace F φ s p q ↦ x.block j) (continuous_block j) hu ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨_, (block_toBesovSpaceCLM f j).symm⟩

/-- *The blocks of an element of $`b^s_{p,\infty}` are limits of Schwartz functions in $`L^p`.* -/
theorem block_mem_closure_of_mem_littleBesov {u : BesovSpace F φ s p ∞}
    (hu : u ∈ littleBesov F φ s p) (j : ℕ) :
    u.block j ∈ closure (Set.range fun f : 𝓢(E, F) ↦ f.toLp p) := by
  rw [← SetLike.mem_coe, coe_littleBesov] at hu
  exact block_mem_closure_of_mem_closure_range_toBesovSpaceCLM hu j

/-- *Band-limited limits of Schwartz functions.* Let $`v \in B^s_{p,\infty}` have as tempered
distribution an $`L^p` function {lean}`w`. If {lean}`w` is an $`L^p` limit of Schwartz functions and
its blocks $`\Delta_k w` vanish for $`k \ge M`, then {lean}`v` lies in the little Besov space
$`b^s_{p,\infty}`. -/
theorem mem_littleBesov_of_toDistr_eq {v : BesovSpace F φ s p ∞}
    {w : Lp F p (volume : Measure E)} (hvw : v.toDistr = w)
    (hw : w ∈ closure (Set.range fun f : 𝓢(E, F) ↦ f.toLp p)) {M : ℕ}
    (hM : ∀ k, M ≤ k → littlewoodPaleyBlock F φ k (w : 𝓢'(E, F)) = 0) :
    v ∈ littleBesov F φ s p := by
  obtain ⟨L, hL⟩ := exists_sum_littlewoodPaleyBlock_littlewoodPaleyBlock (F := F) φ
  set K : ℝ := ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖
  have hK := exists_littlewoodPaleyLowPass_succ_eq_and_norm_le (F := F) φ (p := p)
  obtain ⟨C, hC0, hC⟩ := exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_zero F φ
  -- For a Schwartz function `g` close to `w` in `Lᵖ`, the cut-off `S_{M+1} g` is a Schwartz
  -- function, `S_{M+1} w = w`, and `S_{M+1} (w - g)` has finitely many nonzero blocks, so its
  -- Besov norm is controlled by `‖w - g‖_p`.
  -- `S_{M+1}` fixes `w`.
  have hSw : ∑ j ∈ Finset.range (M + 1), littlewoodPaleyBlock F φ j (w : 𝓢'(E, F)) = w :=
    sum_littlewoodPaleyBlock_eq_self φ _ fun j hj ↦ hM j (Nat.le_of_lt (by simpa using hj))
  rw [← SetLike.mem_coe, coe_littleBesov]
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  set A := 2 ^ (|s| * ((M + L : ℕ) : ℝ)) * C * K
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.1 hw (ε / (A + 1)) (by positivity)
  rw [dist_eq_norm] at hg
  -- The cut-off `h = S_{M+1} g` is a Schwartz function, and `w - h = S_{M+1} (w - g)`.
  set h : 𝓢(E, F) := ∑ j ∈ Finset.range (M + 1),
    SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) g
  obtain ⟨r, hr, hrw⟩ := hK M (w - g.toLp p (volume : Measure E))
  rw [littlewoodPaleyLowPass_apply] at hr
  have hrh : (r : 𝓢'(E, F)) = w - h := by
    rw [← hr, Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_toLp_eq]
    simp only [map_sub, Finset.sum_sub_distrib, h, map_sum,
      littlewoodPaleyBlock_toTemperedDistributionCLM_eq, hSw]
  obtain ⟨x, hxr, hx⟩ := hC s (M + L) r fun k hk ↦ by
    rw [← hr]
    exact (hL k M).2 hk _
  have hxv : x = v - SchwartzMap.toBesovSpaceCLM F φ s p ∞ h := ext <| by
    rw [hxr, hrh, toDistr_sub, hvw, SchwartzMap.toDistr_toBesovSpaceCLM]
  refine ⟨_, ⟨h, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← hxv]
  calc ‖x‖ ≤ 2 ^ (|s| * ((M + L : ℕ) : ℝ)) * C * ‖r‖ := hx
    _ ≤ 2 ^ (|s| * ((M + L : ℕ) : ℝ)) * C * (K * (ε / (A + 1))) := by
        gcongr
        exact hrw.trans (by gcongr)
    _ = A * (ε / (A + 1)) := by ring
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- *The converse.* If the weighted blocks of $`u \in B^s_{p,\infty}` vanish at high frequency and
every block is a limit of Schwartz functions in $`L^p`, then {lean}`u` lies in the little Besov
space. -/
theorem mem_littleBesov_of_tendsto {u : BesovSpace F φ s p ∞}
    (hdecay : Tendsto (fun j : ℕ ↦ 2 ^ (s * j) * ‖u.block j‖) atTop (𝓝 0))
    (hblock : ∀ j, u.block j ∈ closure (Set.range fun f : 𝓢(E, F) ↦ f.toLp p)) :
    u ∈ littleBesov F φ s p := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_lowPass_eq_zero (F := F) (φ := φ)
  rw [← SetLike.mem_coe]
  refine isClosed_littleBesov.mem_of_tendsto (tendsto_partialSumCLM_top_of_tendsto hdecay)
    (Eventually.of_forall fun N ↦ ?_)
  -- `S_N u` is a band-limited `Lᵖ` limit of Schwartz functions.
  have hvw : (partialSumCLM F φ s p ∞ N u).toDistr = (u.lowPass N : 𝓢'(E, F)) := by
    rw [toDistr_partialSumCLM, coe_lowPass, littlewoodPaleyLowPass_apply]
  exact mem_littleBesov_of_toDistr_eq hvw (lowPass_mem_closure_range_toLp hblock N)
    fun k hk ↦ hL u N k hk

/-- *The little Besov space $`b^s_{p,\infty}` is cut out by its blocks:* {lean}`u` lies in the
closure of the Schwartz functions in $`B^s_{p,\infty}` exactly when $`2^{js} \|\Delta_j u\|_p \to 0`
and every block $`\Delta_j u` is a limit of Schwartz functions in $`L^p`. -/
theorem mem_littleBesov_iff {u : BesovSpace F φ s p ∞} :
    u ∈ littleBesov F φ s p ↔
      Tendsto (fun j : ℕ ↦ 2 ^ (s * j) * ‖u.block j‖) atTop (𝓝 0) ∧
        ∀ j, u.block j ∈ closure (Set.range fun f : 𝓢(E, F) ↦ f.toLp p) :=
  ⟨fun hu ↦ ⟨tendsto_rpow_mul_norm_block_of_mem_littleBesov hu,
    block_mem_closure_of_mem_littleBesov hu⟩, fun h ↦ mem_littleBesov_of_tendsto h.1 h.2⟩

/-- *For $`p < \infty`, the little Besov space $`b^s_{p,\infty}` is cut out by the decay of the
weighted blocks:* $`u \in b^s_{p,\infty}` exactly when $`2^{js} \|\Delta_j u\|_p \to 0`, since the
Schwartz functions are dense in $`L^p`. -/
theorem mem_littleBesov_iff_tendsto (hp : p ≠ ∞) {u : BesovSpace F φ s p ∞} :
    u ∈ littleBesov F φ s p ↔ Tendsto (fun j : ℕ ↦ 2 ^ (s * j) * ‖u.block j‖) atTop (𝓝 0) := by
  have hdense := SchwartzMap.denseRange_toLpCLM (F := F) (μ := (volume : Measure E)) hp
  have hcoe : ⇑(SchwartzMap.toLpCLM ℝ F p (volume : Measure E)) = fun f : 𝓢(E, F) ↦ f.toLp p :=
    funext fun _ ↦ SchwartzMap.toLpCLM_apply
  rw [mem_littleBesov_iff, ← hcoe, and_iff_left_iff_imp]
  exact fun _ j ↦ hdense (u.block j)

/-- For every $`1 \le p \le \infty` and $`u \in b^s_{p,\infty}(E, F)`, the dyadic partial sums
$`S_N u` converge to {lean}`u` in the $`B^s_{p,\infty}` norm as $`N \to \infty`. -/
theorem tendsto_partialSumCLM_of_mem_littleBesov {u : BesovSpace F φ s p ∞}
    (hu : u ∈ littleBesov F φ s p) :
    Tendsto (fun N ↦ partialSumCLM F φ s p ∞ N u) atTop (𝓝 u) :=
  tendsto_partialSumCLM_top_of_tendsto (tendsto_rpow_mul_norm_block_of_mem_littleBesov hu)

/-- For every $`1 \le p \le \infty` (including $`p = \infty`), each dyadic partial sum $`S_N` maps
$`b^s_{p,\infty}(E, F)` into itself. -/
theorem partialSumCLM_mem_littleBesov_of_mem {u : BesovSpace F φ s p ∞}
    (hu : u ∈ littleBesov F φ s p) (N : ℕ) :
    partialSumCLM F φ s p ∞ N u ∈ littleBesov F φ s p :=
  littleBesov_le (S := (littleBesov F φ s p).comap (partialSumCLM F φ s p ∞ N).toLinearMap)
    (isClosed_littleBesov.preimage (partialSumCLM F φ s p ∞ N).continuous)
    (fun f ↦ by
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
        SchwartzMap.partialSumCLM_toBesovSpaceCLM]
      exact toBesovSpaceCLM_mem_littleBesov _) hu

/-- For $`1 \le p < \infty`, every dyadic partial sum $`S_N u` lies in $`b^s_{p,\infty}(E, F)`. -/
theorem partialSumCLM_mem_littleBesov (hp : p ≠ ∞) (N : ℕ) (u : BesovSpace F φ s p ∞) :
    partialSumCLM F φ s p ∞ N u ∈ littleBesov F φ s p := by
  rw [← SetLike.mem_coe, coe_littleBesov]
  exact partialSumCLM_mem_closure_range_toBesovSpaceCLM hp N u

/-- *Dyadic partial-sum characterization of $`b^s_{p,\infty}` for $`1 \le p < \infty`.* An element
$`u \in B^s_{p,\infty}(E, F)` lies in $`b^s_{p,\infty}(E, F)` if and only if its dyadic partial sums
$`S_N u` converge to {lean}`u` in the $`B^s_{p,\infty}` norm as $`N \to \infty`. -/
theorem mem_littleBesov_iff_tendsto_partialSumCLM (hp : p ≠ ∞) {u : BesovSpace F φ s p ∞} :
    u ∈ littleBesov F φ s p ↔ Tendsto (fun N ↦ partialSumCLM F φ s p ∞ N u) atTop (𝓝 u) := by
  rw [mem_littleBesov_iff_tendsto hp, tendsto_partialSumCLM_top_iff]

end Submodule

section SmoothClosure

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Compactly supported smooth density in $`b^s_{p,\infty}` -/

/-- Explicit norm approximation in $`b^s_{p,\infty}(E, F)` ($`1 \le p \le \infty`) by compactly
supported Schwartz functions. -/
theorem exists_hasCompactSupport_norm_sub_lt_of_mem_littleBesov
    {u : BesovSpace F φ s p ∞} (hu : u ∈ littleBesov F φ s p) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝓢(E, F), HasCompactSupport (f : E → F) ∧
      ‖u - SchwartzMap.toBesovSpaceCLM F φ s p ∞ f‖ < ε := by
  rw [← SetLike.mem_coe, littleBesov_eq_closure_image_hasCompactSupport] at hu
  obtain ⟨_, ⟨f, hf, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hu ε hε
  exact ⟨f, hf, by rwa [dist_eq_norm] at hdist⟩

variable (F) in
/-- The continuous linear inclusion of Schwartz functions into the little Besov space
$`b^s_{p,\infty}(E, F)`. -/
def _root_.SchwartzMap.toLittleBesovCLM (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : 𝓢(E, F) →L[ℂ] littleBesov F φ s p :=
  (SchwartzMap.toBesovSpaceCLM F φ s p ∞).codRestrict (littleBesov F φ s p)
    toBesovSpaceCLM_mem_littleBesov

@[simp]
theorem _root_.SchwartzMap.coe_toLittleBesovCLM_apply (f : 𝓢(E, F)) :
    (SchwartzMap.toLittleBesovCLM F φ s p f : BesovSpace F φ s p ∞) =
      SchwartzMap.toBesovSpaceCLM F φ s p ∞ f :=
  (rfl)

/-- *Schwartz functions are dense in $`b^s_{p,\infty}(E, F)`* for every $`1 \le p \le \infty`
(including the little Hölder–Zygmund space $`c^s` at $`p = \infty`). -/
theorem _root_.SchwartzMap.denseRange_toLittleBesovCLM (φ : ContDiffBump (0 : E)) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    DenseRange (SchwartzMap.toLittleBesovCLM (E := E) F φ s p) := by
  rw [SchwartzMap.toLittleBesovCLM]
  exact (SchwartzMap.toBesovSpaceCLM F φ s p ∞).denseRange_codRestrict_topologicalClosure

/-- *Compactly supported smooth functions are dense in $`b^s_{p,\infty}(E, F)`* for every
$`1 \le p \le \infty`. -/
theorem _root_.SchwartzMap.dense_image_toLittleBesovCLM_hasCompactSupport
    (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Dense (SchwartzMap.toLittleBesovCLM F φ s p ''
      {f : 𝓢(E, F) | HasCompactSupport (f : E → F)}) :=
  (SchwartzMap.denseRange_toLittleBesovCLM φ s p).dense_image (map_continuous _)
    SchwartzMap.dense_hasCompactSupport

/-- Continuous semilinear maps out of $`b^s_{p,\infty}(E, F)` ($`1 \le p \le \infty`) into a
Hausdorff space are determined by their values on compactly supported Schwartz functions. -/
theorem littleBesov_continuousLinearMap_ext_hasCompactSupport {R : Type*} [Semiring R]
    {σ : ℂ →+* R} {Z : Type*} [AddCommMonoid Z] [Module R Z] [TopologicalSpace Z] [T2Space Z]
    {T T' : littleBesov F φ s p →SL[σ] Z}
    (h : ∀ f : 𝓢(E, F), HasCompactSupport (f : E → F) →
      T (SchwartzMap.toLittleBesovCLM F φ s p f) =
        T' (SchwartzMap.toLittleBesovCLM F φ s p f)) :
    T = T' := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine (SchwartzMap.dense_image_toLittleBesovCLM_hasCompactSupport φ s p).induction ?_
    (isClosed_eq T.continuous T'.continuous) u
  rintro _ ⟨f, hf, rfl⟩
  exact h f hf

/-- Continuous semilinear maps out of $`b^s_{p,\infty}(E, F)` ($`1 \le p \le \infty`) into a
Hausdorff space are determined by their values on Schwartz functions. -/
theorem littleBesov_continuousLinearMap_ext {R : Type*} [Semiring R] {σ : ℂ →+* R}
    {Z : Type*} [AddCommMonoid Z] [Module R Z] [TopologicalSpace Z] [T2Space Z]
    {T T' : littleBesov F φ s p →SL[σ] Z}
    (h : ∀ f : 𝓢(E, F),
      T (SchwartzMap.toLittleBesovCLM F φ s p f) =
        T' (SchwartzMap.toLittleBesovCLM F φ s p f)) :
    T = T' :=
  littleBesov_continuousLinearMap_ext_hasCompactSupport fun f _ ↦ h f

end SmoothClosure

section Invariance

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The little Besov spaces under embeddings and operators -/

/-- A continuous semilinear map between spaces $`B^s_{p,\infty}` (possibly over different base
spaces) that sends compactly supported Schwartz functions into the target little Besov space maps
$`b^s_{p,\infty}(E, F)` into $`b^{s'}_{p',\infty}(E', G)`. -/
theorem map_mem_littleBesov_of_hasCompactSupport
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {φ' : ContDiffBump (0 : E')} {s' : ℝ} {p' : ℝ≥0∞}
    [Fact (1 ≤ p')] {σ : ℂ →+* ℂ} (T : BesovSpace F φ s p ∞ →SL[σ] BesovSpace G φ' s' p' ∞)
    (hT : ∀ f : 𝓢(E, F), HasCompactSupport (f : E → F) →
      T (SchwartzMap.toBesovSpaceCLM F φ s p ∞ f) ∈ littleBesov G φ' s' p')
    {u : BesovSpace F φ s p ∞} (hu : u ∈ littleBesov F φ s p) :
    T u ∈ littleBesov G φ' s' p' := by
  rw [← SetLike.mem_coe, littleBesov_eq_closure_image_hasCompactSupport] at hu
  exact (Set.MapsTo.closure_left (by rintro _ ⟨f, hf, rfl⟩; exact hT f hf)
    T.continuous isClosed_littleBesov) hu

/-- A continuous semilinear map between spaces $`B^s_{p,\infty}` (possibly over different base
spaces) that sends Schwartz functions into the target little Besov space maps
$`b^s_{p,\infty}(E, F)` into $`b^{s'}_{p',\infty}(E', G)`. -/
theorem map_mem_littleBesov_of_toBesovSpaceCLM
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {φ' : ContDiffBump (0 : E')} {s' : ℝ} {p' : ℝ≥0∞}
    [Fact (1 ≤ p')] {σ : ℂ →+* ℂ} (T : BesovSpace F φ s p ∞ →SL[σ] BesovSpace G φ' s' p' ∞)
    (hT : ∀ f : 𝓢(E, F), T (SchwartzMap.toBesovSpaceCLM F φ s p ∞ f) ∈ littleBesov G φ' s' p')
    {u : BesovSpace F φ s p ∞} (hu : u ∈ littleBesov F φ s p) :
    T u ∈ littleBesov G φ' s' p' :=
  map_mem_littleBesov_of_hasCompactSupport T (fun f _ ↦ hT f) hu

/-- A continuous linear map between Besov spaces that keeps the underlying tempered distribution
maps limits of Schwartz functions to limits of Schwartz functions. -/
theorem map_mem_closure_range_toBesovSpaceCLM {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {φ' : ContDiffBump (0 : E)} {s' : ℝ} {p' q' : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    (T : BesovSpace F φ s p q →L[ℂ] BesovSpace F φ' s' p' q') (hT : ∀ u, (T u).toDistr = u.toDistr)
    {u : BesovSpace F φ s p q}
    (hu : u ∈ closure (Set.range (SchwartzMap.toBesovSpaceCLM F φ s p q))) :
    T u ∈ closure (Set.range (SchwartzMap.toBesovSpaceCLM F φ' s' p' q')) := by
  refine map_mem_closure T.continuous hu ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨f, ext (by simp only [hT, SchwartzMap.toDistr_toBesovSpaceCLM])⟩

/-- A continuous linear map between spaces $`B^s_{p,\infty}` that keeps the underlying tempered
distribution maps the little Besov space into the little Besov space. -/
theorem map_mem_littleBesov {φ' : ContDiffBump (0 : E)} {s' : ℝ} {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    (T : BesovSpace F φ s p ∞ →L[ℂ] BesovSpace F φ' s' p' ∞) (hT : ∀ u, (T u).toDistr = u.toDistr)
    {u : BesovSpace F φ s p ∞} (hu : u ∈ littleBesov F φ s p) : T u ∈ littleBesov F φ' s' p' := by
  rw [← SetLike.mem_coe, coe_littleBesov] at hu ⊢
  exact map_mem_closure_range_toBesovSpaceCLM T hT hu

/-- {name}`bumpEquiv` maps $`b^s_{p,\infty}` into $`b^s_{p,\infty}` for any other bump {lean}`φ'`.
-/
theorem bumpEquiv_mem_littleBesov (φ' : ContDiffBump (0 : E)) {u : BesovSpace F φ s p ∞}
    (hu : u ∈ littleBesov F φ s p) :
    bumpEquiv F φ φ' s p ∞ u ∈ littleBesov F φ' s p := by
  have := map_mem_littleBesov
    (bumpEquiv F φ φ' s p ∞ : BesovSpace F φ s p ∞ →L[ℂ] BesovSpace F φ' s p ∞)
    (fun _ ↦ by simp) hu
  rwa [ContinuousLinearEquiv.coe_coe] at this

/-- *The little Besov space does not depend on the bump function.* -/
@[simp]
theorem bumpEquiv_mem_littleBesov_iff (φ' : ContDiffBump (0 : E)) {u : BesovSpace F φ s p ∞} :
    bumpEquiv F φ φ' s p ∞ u ∈ littleBesov F φ' s p ↔ u ∈ littleBesov F φ s p := by
  refine ⟨fun h ↦ ?_, bumpEquiv_mem_littleBesov φ'⟩
  have h' := bumpEquiv_mem_littleBesov φ h
  rwa [← bumpEquiv_symm, ContinuousLinearEquiv.symm_apply_apply] at h'

variable (F) in
/-- *Equivalence of little Besov norms across Littlewood–Paley partitions.* Two smooth bump
functions {lean}`φ` and {lean}`φ'` define canonically isomorphic Banach spaces $`b^s_{p,\infty}`. -/
def littleBesovBumpEquiv (φ φ' : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    littleBesov F φ s p ≃L[ℂ] littleBesov F φ' s p :=
  (bumpEquiv F φ φ' s p ∞).ofSubmodules _ _ <| by
    ext v
    simp [Submodule.mem_map_equiv]

@[simp]
theorem coe_littleBesovBumpEquiv_apply (φ' : ContDiffBump (0 : E)) (u : littleBesov F φ s p) :
    (littleBesovBumpEquiv F φ φ' s p u : BesovSpace F φ' s p ∞) = bumpEquiv F φ φ' s p ∞ u :=
  ContinuousLinearEquiv.ofSubmodules_apply _ _ u

@[simp]
theorem _root_.SchwartzMap.littleBesovBumpEquiv_toLittleBesovCLM (φ' : ContDiffBump (0 : E))
    (f : 𝓢(E, F)) :
    littleBesovBumpEquiv F φ φ' s p (SchwartzMap.toLittleBesovCLM F φ s p f) =
      SchwartzMap.toLittleBesovCLM F φ' s p f :=
  Subtype.ext (by simp)

@[simp]
theorem littleBesovBumpEquiv_symm (φ' : ContDiffBump (0 : E)) :
    (littleBesovBumpEquiv F φ φ' s p).symm = littleBesovBumpEquiv F φ' φ s p :=
  ContinuousLinearEquiv.ext <| funext fun _ ↦ Subtype.ext <| by simp [littleBesovBumpEquiv]

/-- *Monotonicity in the smoothness:* $`b^s_{p,\infty} \subseteq b^{s'}_{p,\infty}` for $`s' \le s`.
-/
theorem inclusion_mem_littleBesov {s' : ℝ} (hs : s' ≤ s) {u : BesovSpace F φ s p ∞}
    (hu : u ∈ littleBesov F φ s p) : inclusion F φ p hs le_rfl u ∈ littleBesov F φ s' p :=
  map_mem_littleBesov _ (toDistr_inclusion hs le_rfl) hu

/-- For $`1 \le p < \infty`, $`s' \le s` and $`q < \infty`, the inclusion
$`B^s_{p,q} \to B^{s'}_{p,\infty}` lands in $`b^{s'}_{p,\infty}`. -/
theorem inclusion_le_top_mem_littleBesov (hp : p ≠ ∞) {s' : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hs : s' ≤ s) (hq : q ≠ ∞) (u : BesovSpace F φ s p q) :
    inclusion F φ p hs le_top u ∈ littleBesov F φ s' p := by
  rw [mem_littleBesov_iff_tendsto hp]
  simpa only [block_inclusion] using tendsto_rpow_mul_norm_block hq (inclusion F φ p hs le_rfl u)

open scoped BesselPotentialSpace in
/-- *For $`1 \le p < \infty`, $`H^{s,p}(E, F) \subseteq b^s_{p,\infty}(E, F)`.* Since Schwartz
functions are dense in $`H^{s,p}(E, F)` for $`p < \infty` and
{lean}`BesselPotentialSpace.toBesovSpace (s := s) (p := p) (F := F) φ`
is continuous, its range lies in $`b^s_{p,\infty}(E, F)`. -/
theorem _root_.BesselPotentialSpace.toBesovSpace_mem_littleBesov (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : H^{s, p}(E, F)) :
    BesselPotentialSpace.toBesovSpace φ u ∈ littleBesov F φ s p := by
  have hu : u ∈ closure (Set.range (SchwartzMap.toBesselPotentialSpaceCLM s p)) :=
    SchwartzMap.denseRange_toBesselPotentialSpaceCLM s hp u
  exact (Set.MapsTo.closure_left
    (by rintro _ ⟨f, rfl⟩; simp [SchwartzMap.toBesovSpace_toBesselPotentialSpaceCLM])
    (BesselPotentialSpace.toBesovSpace φ).continuous isClosed_littleBesov) hu

/-- *The Bernstein embedding of the little Besov spaces:*
$`b^s_{p,\infty} \subseteq b^{s - n (1/p - 1/r)}_{r,\infty}` for $`p \le r`. -/
theorem inclusionOfExponentLE_mem_littleBesov {r : ℝ≥0∞} [Fact (1 ≤ r)] (hpr : p ≤ r)
    {u : BesovSpace F φ s p ∞} (hu : u ∈ littleBesov F φ s p) :
    inclusionOfExponentLE F φ ∞ hpr u ∈
      littleBesov F φ (s - Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) r :=
  map_mem_littleBesov _ (toDistr_inclusionOfExponentLE hpr) hu

/-- *A loss of smoothness lands in the little space for $`p < \infty`:*
$`B^s_{p,q} \subseteq b^{s'}_{p,\infty}` for $`s' < s`, since the weighted blocks of $`B^{s'}_{p,1}`
vanish at high frequency. -/
theorem inclusionOfLT_mem_littleBesov (hp : p ≠ ∞) {s' : ℝ} (hs : s' < s) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (u : BesovSpace F φ s p q) :
    inclusionOfLT F φ p q ∞ hs u ∈ littleBesov F φ s' p := by
  rw [mem_littleBesov_iff_tendsto hp]
  simpa only [block_inclusionOfLT] using
    tendsto_rpow_mul_norm_block ENNReal.one_ne_top (inclusionOfLT F φ p q 1 hs u)

/-- *Closure of higher-regularity Besov spaces* (compare Bergh–Löfström, Theorem 3.4.2(c)). For
$`1 \le p < \infty`, $`1 \le q \le \infty` and $`s < s'`, the little Besov space
$`b^s_{p,\infty}(E, F)` is the closure in $`B^s_{p,\infty}(E, F)` of the image of
$`B^{s'}_{p,q}(E, F)`. -/
theorem littleBesov_eq_closure_range_inclusionOfLT (hp : p ≠ ∞) {s' : ℝ} (hs : s < s')
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    (littleBesov F φ s p : Set (BesovSpace F φ s p ∞)) =
      closure (Set.range (inclusionOfLT F φ p q ∞ hs)) := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_) ?_
  · exact mem_closure_of_tendsto (tendsto_partialSumCLM_of_mem_littleBesov hu)
      (Eventually.of_forall fun N ↦ partialSumCLM_mem_range_inclusionOfLT hs q N u)
  · refine closure_minimal ?_ isClosed_littleBesov
    rintro _ ⟨v, rfl⟩
    exact inclusionOfLT_mem_littleBesov hp hs v

/-- {name}`BesovSpace.postcomp` maps $`b^s_{p,\infty}(E, F)` into $`b^s_{p,\infty}(E, G)`. -/
theorem postcomp_mem_littleBesov (L : F →L[ℂ] G) {u : BesovSpace F φ s p ∞}
    (hu : u ∈ littleBesov F φ s p) :
    postcomp φ s p ∞ L u ∈ littleBesov G φ s p :=
  map_mem_littleBesov_of_toBesovSpaceCLM (postcomp φ s p ∞ L) (fun f ↦ by
    rw [← SchwartzMap.toBesovSpaceCLM_postcompCLM]
    exact toBesovSpaceCLM_mem_littleBesov _) hu

/-- On Schwartz functions, post-composition in $`b^s_{p,\infty}` agrees with
{name}`SchwartzMap.postcompCLM`. -/
theorem _root_.SchwartzMap.toLittleBesovCLM_postcompCLM (L : F →L[ℂ] G) (f : 𝓢(E, F)) :
    (SchwartzMap.toLittleBesovCLM G φ s p (f.postcompCLM L) : BesovSpace G φ s p ∞) =
      postcomp φ s p ∞ L (SchwartzMap.toLittleBesovCLM F φ s p f) :=
  SchwartzMap.toBesovSpaceCLM_postcompCLM L f

theorem postcompEquiv_mem_littleBesov_iff (e : F ≃L[ℂ] G) {u : BesovSpace F φ s p ∞} :
    postcompEquiv φ s p ∞ e u ∈ littleBesov G φ s p ↔ u ∈ littleBesov F φ s p := by
  refine ⟨fun h ↦ ?_, fun hu ↦ by
    rw [postcompEquiv_apply]; exact postcomp_mem_littleBesov (e : F →L[ℂ] G) hu⟩
  have h' := postcomp_mem_littleBesov (e.symm : G →L[ℂ] F) h
  rwa [← postcompEquiv_apply, ← postcompEquiv_symm, ContinuousLinearEquiv.symm_apply_apply] at h'

@[simp]
theorem postcomp_coe_equiv_mem_littleBesov_iff (e : F ≃L[ℂ] G) {u : BesovSpace F φ s p ∞} :
    postcomp φ s p ∞ (e : F →L[ℂ] G) u ∈ littleBesov G φ s p ↔ u ∈ littleBesov F φ s p := by
  rw [← postcompEquiv_apply, postcompEquiv_mem_littleBesov_iff]

variable (φ s p) in
/-- A continuous linear equivalence {lean}`e : F ≃L[ℂ] G` on the fiber induces an isomorphism of
little Besov spaces
{lean}`littleBesov F φ s p ≃L[ℂ] littleBesov G φ s p`. -/
def littleBesovPostcompEquiv (e : F ≃L[ℂ] G) :
    littleBesov F φ s p ≃L[ℂ] littleBesov G φ s p :=
  (postcompEquiv φ s p ∞ e).ofSubmodules (littleBesov F φ s p) (littleBesov G φ s p) <| by
    ext v
    simp [Submodule.mem_map_equiv]

@[simp]
theorem coe_littleBesovPostcompEquiv_apply (e : F ≃L[ℂ] G) (u : littleBesov F φ s p) :
    (littleBesovPostcompEquiv φ s p e u : BesovSpace G φ s p ∞) = postcompEquiv φ s p ∞ e u :=
  ContinuousLinearEquiv.ofSubmodules_apply _ _ u

@[simp]
theorem _root_.SchwartzMap.littleBesovPostcompEquiv_toLittleBesovCLM (e : F ≃L[ℂ] G)
    (f : 𝓢(E, F)) :
    littleBesovPostcompEquiv φ s p e (SchwartzMap.toLittleBesovCLM F φ s p f) =
      SchwartzMap.toLittleBesovCLM G φ s p (f.postcompCLM (e : F →L[ℂ] G)) :=
  Subtype.ext (by simp [SchwartzMap.toBesovSpaceCLM_postcompCLM])

@[simp]
theorem littleBesovPostcompEquiv_symm (e : F ≃L[ℂ] G) :
    (littleBesovPostcompEquiv φ s p e).symm = littleBesovPostcompEquiv φ s p e.symm :=
  ContinuousLinearEquiv.ext <| funext fun _ ↦ Subtype.ext <| by simp [littleBesovPostcompEquiv]

open scoped ContDiff in
/-- *Fourier multipliers on little Besov spaces.* A smooth symbol {lean}`g` of order {lean}`m` maps
$`b^s_{p,\infty}` into $`b^{s - m}_{p,\infty}` for every $`1 \le p \le \infty`. -/
theorem fourierMultiplierCLM_mem_littleBesov {g : E → ℂ} {m s' : ℝ} (hg : ContDiff ℝ ∞ g)
    (hgm : ∀ i : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ i g ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2))
    (hs : s' = s - m) {u : BesovSpace F φ s p ∞} (hu : u ∈ littleBesov F φ s p) :
    fourierMultiplierCLM F φ p ∞ hg hgm hs u ∈ littleBesov F φ s' p :=
  map_mem_littleBesov_of_toBesovSpaceCLM (fourierMultiplierCLM F φ p ∞ hg hgm hs)
    (fun f ↦ by simp) hu

/-- {name}`besselPotentialEquiv` maps $`b^s_{p,\infty}` into $`b^{s - t}_{p,\infty}` for every
$`1 \le p \le \infty`. -/
theorem besselPotentialEquiv_mem_littleBesov (t : ℝ) {s' : ℝ} (hs : s' = s - t)
    {u : BesovSpace F φ s p ∞} (hu : u ∈ littleBesov F φ s p) :
    besselPotentialEquiv F φ p ∞ t hs u ∈ littleBesov F φ s' p :=
  map_mem_littleBesov_of_toBesovSpaceCLM (besselPotentialEquiv F φ p ∞ t hs).toContinuousLinearMap
    (fun f ↦ by simp) hu

@[simp]
theorem besselPotentialEquiv_mem_littleBesov_iff (t : ℝ) {s' : ℝ} (hs : s' = s - t)
    {u : BesovSpace F φ s p ∞} :
    besselPotentialEquiv F φ p ∞ t hs u ∈ littleBesov F φ s' p ↔ u ∈ littleBesov F φ s p := by
  refine ⟨fun h ↦ ?_, besselPotentialEquiv_mem_littleBesov t hs⟩
  have h' := besselPotentialEquiv_mem_littleBesov (-t)
    (by rw [hs, sub_neg_eq_add, sub_add_cancel]) h
  rwa [← besselPotentialEquiv_symm t hs, ContinuousLinearEquiv.symm_apply_apply] at h'

variable (F φ p) in
/-- *Bessel-potential lifting isomorphism on little Besov spaces.* For $`s' = s - t`, $`J^t`
restricts to a continuous linear equivalence
$`b^s_{p,\infty}(E, F) \simeq_{L[\mathbb{C}]} b^{s'}_{p,\infty}(E, F)`. -/
def littleBesovBesselPotentialEquiv (t : ℝ) {s s' : ℝ} (hs : s' = s - t) :
    littleBesov F φ s p ≃L[ℂ] littleBesov F φ s' p :=
  (besselPotentialEquiv F φ p ∞ t hs).ofSubmodules _ _ <| by
    ext v
    simp [Submodule.mem_map_equiv]

@[simp]
theorem coe_littleBesovBesselPotentialEquiv_apply (t : ℝ) {s' : ℝ} (hs : s' = s - t)
    (u : littleBesov F φ s p) :
    (littleBesovBesselPotentialEquiv F φ p t hs u : BesovSpace F φ s' p ∞) =
      besselPotentialEquiv F φ p ∞ t hs u :=
  ContinuousLinearEquiv.ofSubmodules_apply _ _ u

@[simp]
theorem _root_.SchwartzMap.littleBesovBesselPotentialEquiv_toLittleBesovCLM (t : ℝ) {s' : ℝ}
    (hs : s' = s - t) (f : 𝓢(E, F)) :
    littleBesovBesselPotentialEquiv F φ p t hs (SchwartzMap.toLittleBesovCLM F φ s p f) =
      SchwartzMap.toLittleBesovCLM F φ s' p
        (SchwartzMap.fourierMultiplierCLM F
          (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) f) :=
  Subtype.ext (by simp)

@[simp]
theorem littleBesovBesselPotentialEquiv_symm (t : ℝ) {s' : ℝ} (hs : s' = s - t) :
    (littleBesovBesselPotentialEquiv F φ p t hs).symm =
      littleBesovBesselPotentialEquiv F φ p (-t) (by rw [hs, sub_neg_eq_add, sub_add_cancel]) :=
  ContinuousLinearEquiv.ext <| funext fun _ ↦
    Subtype.ext <| by simp [littleBesovBesselPotentialEquiv]

/-- *Smooth multipliers of little Besov spaces.* Multiplication by a function
$`g : E \to \mathbb{C}` with bounded derivatives up to order $`\lfloor|s|\rfloor_+ + 1` maps
$`b^s_{p,\infty}(E, F)` into itself for every $`1 \le p \le \infty`. -/
theorem smulLeftCLM_mem_littleBesov {g : E → ℂ}
    (hbd : ∀ n ≤ ⌊|s|⌋₊ + 1, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C)
    {u : BesovSpace F φ s p ∞} (hu : u ∈ littleBesov F φ s p) :
    smulLeftCLM F φ s p ∞ g hbd u ∈ littleBesov F φ s p :=
  map_mem_littleBesov_of_toBesovSpaceCLM (smulLeftCLM F φ s p ∞ g hbd) (fun f ↦ by simp) hu

end Invariance

end TauCeti.BesovSpace

namespace TemperedDistribution

section Predicate

variable (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A tempered distribution {lean}`u` lies in the *little Besov space* $`b^s_{p,\infty}` built from
the Littlewood–Paley partition of {lean}`φ` if {lean}`u` is the underlying distribution of an
element of {lean}`TauCeti.BesovSpace.littleBesov F φ s p` (equivalently, every block $`\Delta_j u`
is an $`L^p` function in the $`L^p` closure of $`\mathcal{S}(E, F)` and
$`2^{js} \|\Delta_j u\|_p \to 0`; for $`p < \infty` the decay condition alone suffices). -/
def MemLittleBesov (u : 𝓢'(E, F)) : Prop :=
  ∃ v ∈ TauCeti.BesovSpace.littleBesov F φ s p, v.toDistr = u

variable {φ s p}

@[simp]
theorem _root_.TauCeti.BesovSpace.memLittleBesov_toDistr_iff
    {u : TauCeti.BesovSpace F φ s p ∞} :
    u.toDistr.MemLittleBesov φ s p ↔ u ∈ TauCeti.BesovSpace.littleBesov F φ s p :=
  ⟨fun ⟨_, hv, hvu⟩ ↦ TauCeti.BesovSpace.ext hvu ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩

/-- A tempered distribution $`u \in B^s_{p,\infty}` bundled into
{forward_lean (ns := TauCeti.BesovSpace)}`BesovSpace` lies in
{name (full := TauCeti.BesovSpace.littleBesov)}`littleBesov` if and only if {lean}`u` satisfies
{name}`MemLittleBesov`. -/
@[simp]
theorem MemBesov.toBesovSpace_mem_littleBesov_iff {u : 𝓢'(E, F)} (hu : u.MemBesov φ s p ∞) :
    hu.toBesovSpace ∈ TauCeti.BesovSpace.littleBesov F φ s p ↔ u.MemLittleBesov φ s p := by
  rw [← TauCeti.BesovSpace.memLittleBesov_toDistr_iff, hu.toDistr_toBesovSpace]

/-- Every element of the little Besov space $`b^s_{p,\infty}` lies in $`B^s_{p,\infty}`. -/
theorem MemLittleBesov.memBesov {u : 𝓢'(E, F)} (hu : u.MemLittleBesov φ s p) :
    u.MemBesov φ s p ∞ := by
  obtain ⟨v, -, rfl⟩ := hu
  exact v.memBesov_toDistr

/-- *Block characterization of {name}`MemLittleBesov`.* For every $`1 \le p \le \infty`,
$`u \in b^s_{p,\infty}` if and only if every block $`\Delta_j u` is an $`L^p` function $`f_j` in the
$`L^p` closure of $`\mathcal{S}(E, F)` and $`2^{js} \|f_j\|_p \to 0`. -/
theorem memLittleBesov_iff {u : 𝓢'(E, F)} :
    u.MemLittleBesov φ s p ↔ ∃ f : ℕ → Lp F p (volume : Measure E),
      (∀ j, littlewoodPaleyBlock F φ j u = f j) ∧
        Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) atTop (𝓝 0) ∧
          ∀ j, f j ∈ closure (Set.range fun g : 𝓢(E, F) ↦ g.toLp p) := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hdecay, hblock⟩ := TauCeti.BesovSpace.mem_littleBesov_iff.1 hv
    exact ⟨v.block, fun j ↦ (TauCeti.BesovSpace.coe_block v j).symm, hdecay, hblock⟩
  · rintro ⟨f, hf, hdecay, hblock⟩
    have hu : u.MemBesov φ s p ∞ := memBesov_iff.2 ⟨f, hf, memℓp_infty hdecay.norm.bddAbove_range⟩
    have hblk (j : ℕ) : hu.toBesovSpace.block j = f j :=
      Lp.toTemperedDistribution_injective <| by
        simp only [TauCeti.BesovSpace.coe_block, hu.toDistr_toBesovSpace, hf]
    refine hu.toBesovSpace_mem_littleBesov_iff.1
      (TauCeti.BesovSpace.mem_littleBesov_iff.2 ⟨?_, ?_⟩)
    · simpa only [hblk] using hdecay
    · simpa only [hblk] using hblock

/-- *For $`1 \le p < \infty`, {name}`MemLittleBesov` is cut out by high-frequency decay of the
blocks.* -/
theorem memLittleBesov_iff_tendsto (hp : p ≠ ∞) {u : 𝓢'(E, F)} :
    u.MemLittleBesov φ s p ↔ ∃ f : ℕ → Lp F p (volume : Measure E),
      (∀ j, littlewoodPaleyBlock F φ j u = f j) ∧
        Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) atTop (𝓝 0) := by
  have hdense := SchwartzMap.denseRange_toLpCLM (F := F) (μ := (volume : Measure E)) hp
  have hcoe : ⇑(SchwartzMap.toLpCLM ℝ F p (volume : Measure E)) = fun g : 𝓢(E, F) ↦ g.toLp p :=
    funext fun _ ↦ SchwartzMap.toLpCLM_apply
  rw [memLittleBesov_iff, ← hcoe]
  exact exists_congr fun f ↦ and_congr_right fun _ ↦ and_iff_left fun j ↦ hdense (f j)

@[simp]
theorem MemLittleBesov.zero : (0 : 𝓢'(E, F)).MemLittleBesov φ s p :=
  ⟨0, Submodule.zero_mem _, TauCeti.BesovSpace.toDistr_zero⟩

theorem MemLittleBesov.add {u v : 𝓢'(E, F)} (hu : u.MemLittleBesov φ s p)
    (hv : v.MemLittleBesov φ s p) : (u + v).MemLittleBesov φ s p := by
  obtain ⟨u', hu', rfl⟩ := hu
  obtain ⟨v', hv', rfl⟩ := hv
  exact ⟨u' + v', Submodule.add_mem _ hu' hv', TauCeti.BesovSpace.toDistr_add u' v'⟩

theorem MemLittleBesov.smul {u : 𝓢'(E, F)} (hu : u.MemLittleBesov φ s p) (c : ℂ) :
    (c • u).MemLittleBesov φ s p := by
  obtain ⟨u', hu', rfl⟩ := hu
  exact ⟨c • u', Submodule.smul_mem _ c hu', TauCeti.BesovSpace.toDistr_smul c u'⟩

theorem MemLittleBesov.neg {u : 𝓢'(E, F)} (hu : u.MemLittleBesov φ s p) :
    (-u).MemLittleBesov φ s p := by
  simpa using hu.smul (-1)

theorem MemLittleBesov.sub {u v : 𝓢'(E, F)} (hu : u.MemLittleBesov φ s p)
    (hv : v.MemLittleBesov φ s p) : (u - v).MemLittleBesov φ s p := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

/-- A finite sum of tempered distributions in $`b^s_{p,\infty}(E, F)` lies in
$`b^s_{p,\infty}(E, F)`. -/
theorem MemLittleBesov.sum {ι : Type*} {t : Finset ι} {g : ι → 𝓢'(E, F)}
    (hg : ∀ i ∈ t, (g i).MemLittleBesov φ s p) : (∑ i ∈ t, g i).MemLittleBesov φ s p :=
  Finset.sum_induction g (MemLittleBesov φ s p) (fun _ _ ↦ MemLittleBesov.add) MemLittleBesov.zero
    hg

/-- Every dyadic partial sum $`\sum_{j < N} \Delta_j u` of $`u \in b^s_{p,\infty}(E, F)`
($`1 \le p \le \infty`) lies in $`b^s_{p,\infty}(E, F)`. -/
theorem MemLittleBesov.sum_littlewoodPaleyBlock {u : 𝓢'(E, F)} (hu : u.MemLittleBesov φ s p)
    (N : ℕ) : (∑ j ∈ Finset.range N, littlewoodPaleyBlock F φ j u).MemLittleBesov φ s p := by
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨_, TauCeti.BesovSpace.partialSumCLM_mem_littleBesov_of_mem hv N,
    TauCeti.BesovSpace.toDistr_partialSumCLM N v⟩

/-- *Monotonicity of little Besov spaces.* For $`s' \le s`,
$`b^s_{p,\infty} \subseteq b^{s'}_{p,\infty}`. -/
theorem MemLittleBesov.mono {u : 𝓢'(E, F)} {s' : ℝ} (hu : u.MemLittleBesov φ s p) (hs : s' ≤ s) :
    u.MemLittleBesov φ s' p := by
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨_, TauCeti.BesovSpace.inclusion_mem_littleBesov hs hv,
    TauCeti.BesovSpace.toDistr_inclusion hs le_rfl v⟩

/-- *Independence of the bump function.* A tempered distribution in $`b^s_{p,\infty}` built from
{lean}`φ` lies in $`b^s_{p,\infty}` built from any other bump function {lean}`φ'`. -/
theorem MemLittleBesov.of_bump {u : 𝓢'(E, F)} (hu : u.MemLittleBesov φ s p)
    (φ' : ContDiffBump (0 : E)) : u.MemLittleBesov φ' s p := by
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨_, TauCeti.BesovSpace.bumpEquiv_mem_littleBesov φ' hv,
    TauCeti.BesovSpace.toDistr_bumpEquiv φ' v⟩

/-- *Unbundled Bernstein embedding on {name}`MemLittleBesov`.* -/
theorem MemLittleBesov.mono_exponent {u : 𝓢'(E, F)} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hu : u.MemLittleBesov φ s p) (hpr : p ≤ r) :
    u.MemLittleBesov φ (s - Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) r := by
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨_, TauCeti.BesovSpace.inclusionOfExponentLE_mem_littleBesov hpr hv,
    TauCeti.BesovSpace.toDistr_inclusionOfExponentLE hpr v⟩

/-- Applying a continuous linear map {lean}`L : F →L[ℂ] G` to the values of a distribution in
$`b^s_{p,\infty}(E, F)` produces a distribution in $`b^s_{p,\infty}(E, G)`. -/
theorem MemLittleBesov.postcomp {u : 𝓢'(E, F)} (hu : u.MemLittleBesov φ s p) (L : F →L[ℂ] G) :
    MemLittleBesov φ s p (PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L u : 𝓢'(E, G)) := by
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨_, TauCeti.BesovSpace.postcomp_mem_littleBesov L hv,
    TauCeti.BesovSpace.toDistr_postcomp L v⟩

/-- *Little Besov regularity is tested on coordinates.* For a basis $`(e_j)` of a finite-dimensional
{lean}`F` with coordinate functionals $`(c_j)`, a tempered distribution {lean}`u` with values in
{lean}`F` lies in $`b^s_{p,\infty}(E, F)` exactly when each coordinate $`\psi \mapsto c_j(u(\psi))`
lies in $`b^s_{p,\infty}(E, \mathbb{C})`. -/
theorem memLittleBesov_iff_forall_postcomp_coord [FiniteDimensional ℂ F] {ι : Type*}
    (b : Module.Basis ι ℂ F) {u : 𝓢'(E, F)} :
    u.MemLittleBesov φ s p ↔
      ∀ j, MemLittleBesov φ s p
        (PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (b.coord j).toContinuousLinearMap u) := by
  refine ⟨fun hu j ↦ hu.postcomp _, fun h ↦ ?_⟩
  have := FiniteDimensional.fintypeBasisIndex b
  rw [← PointwiseConvergenceCLM.sum_postcomp_toSpanSingleton_coord b u]
  exact MemLittleBesov.sum fun j _ ↦ (h j).postcomp _

/-- Applying a continuous conjugate-linear map {lean}`L : F →L⋆[ℂ] G`, for instance complex
conjugation, to the values of a distribution in $`b^s_{p,\infty}(E, F)` produces a distribution in
$`b^s_{p,\infty}(E, G)`: its blocks are the $`L^p` functions $`L \circ \Delta_j u`, which are $`L^p`
limits of the Schwartz functions $`L \circ f`. -/
theorem MemLittleBesov.conjPostcompCLM {u : 𝓢'(E, F)} (hu : u.MemLittleBesov φ s p)
    (L : F →L⋆[ℂ] G) : (conjPostcompCLM L u).MemLittleBesov φ s p := by
  obtain ⟨f, hf, hdecay, hclos⟩ := memLittleBesov_iff.1 hu
  -- `L` is real-linear, so it maps the Schwartz functions to Schwartz functions.
  let Lℝ : F →L[ℝ] G := (L : F →+ G).toRealLinearMap L.continuous
  have hS (g : 𝓢(E, F)) : L.compLp (g.toLp p) = (SchwartzMap.postcompCLM Lℝ g).toLp p := by
    rw [SchwartzMap.toLp_postcompCLM]
    apply Lp.ext
    filter_upwards [L.coeFn_compLp (g.toLp p), Lℝ.coeFn_compLp (g.toLp p)] with x h₁ h₂
    simp [h₁, h₂, Lℝ]
  -- `L.compLpL` is `L.compLp`, bundled as a continuous map on `Lᵖ`.
  refine memLittleBesov_iff.2 ⟨fun j ↦ L.compLp (f j), fun j ↦ ?_,
    squeeze_zero (fun j ↦ by positivity) (fun j ↦ ?_) (by simpa using hdecay.const_mul ‖L‖),
    fun j ↦ map_mem_closure (L.compLpL p volume).continuous (hclos j) ?_⟩
  · rw [littlewoodPaleyBlock_conjPostcompCLM, hf j]
    exact conjPostcompCLM_toTemperedDistribution_eq L (f j)
  · rw [mul_left_comm]
    gcongr
    exact L.norm_compLp_le (f j)
  · rintro _ ⟨g, rfl⟩
    exact ⟨_, (hS g).symm⟩

open scoped ContDiff in
/-- *Unbundled Fourier multiplier theorem on {name}`MemLittleBesov`.* -/
theorem MemLittleBesov.fourierMultiplierCLM {g : E → ℂ} {m : ℝ} (hg : ContDiff ℝ ∞ g)
    (hgm : ∀ i : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ i g ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2))
    {u : 𝓢'(E, F)} (hu : u.MemLittleBesov φ s p) :
    (TemperedDistribution.fourierMultiplierCLM F g u).MemLittleBesov φ (s - m) p := by
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨_, TauCeti.BesovSpace.fourierMultiplierCLM_mem_littleBesov hg hgm rfl hv,
    TauCeti.BesovSpace.toDistr_fourierMultiplierCLM hg hgm rfl v⟩

/-- The Bessel potential $`J^t` maps $`b^s_{p,\infty}` to $`b^{s - t}_{p,\infty}`. -/
theorem MemLittleBesov.besselPotential {u : 𝓢'(E, F)} (hu : u.MemLittleBesov φ s p) (t : ℝ) :
    (besselPotential E F t u).MemLittleBesov φ (s - t) p := by
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨_, TauCeti.BesovSpace.besselPotentialEquiv_mem_littleBesov t rfl hv,
    TauCeti.BesovSpace.toDistr_besselPotentialEquiv t rfl v⟩

/-- *The lifting property of little Besov spaces.* $`J^t u \in b^s_{p,\infty}` if and only if
$`u \in b^{t + s}_{p,\infty}`. -/
@[simp]
theorem memLittleBesov_besselPotential_iff {u : 𝓢'(E, F)} {t : ℝ} :
    (besselPotential E F t u).MemLittleBesov φ s p ↔ u.MemLittleBesov φ (t + s) p :=
  ⟨fun h ↦ by simpa [add_comm s t] using h.besselPotential (-t),
    fun hu ↦ by simpa using hu.besselPotential t⟩

/-- *Unbundled smooth multiplier theorem on {name}`MemLittleBesov`.* -/
theorem MemLittleBesov.smulLeftCLM {u : 𝓢'(E, F)} (hu : u.MemLittleBesov φ s p) {g : E → ℂ}
    (hbd : ∀ n ≤ ⌊|s|⌋₊ + 1, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C) :
    (TemperedDistribution.smulLeftCLM F g u).MemLittleBesov φ s p := by
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨_, TauCeti.BesovSpace.smulLeftCLM_mem_littleBesov hbd hv,
    TauCeti.BesovSpace.toDistr_smulLeftCLM hbd v⟩

/-- *For $`1 \le p < \infty`, $`H^{s,p}(E, F) \subseteq b^s_{p,\infty}(E, F)` on tempered
distributions.* -/
theorem MemSobolev.memLittleBesov (hp : p ≠ ∞) {u : 𝓢'(E, F)} (hu : u.MemSobolev s p)
    (φ : ContDiffBump (0 : E)) : u.MemLittleBesov φ s p :=
  ⟨BesselPotentialSpace.toBesovSpace φ hu.toBesselPotentialSpace,
    BesselPotentialSpace.toBesovSpace_mem_littleBesov φ hp hu.toBesselPotentialSpace, by simp⟩

/-- *For $`1 \le p < \infty`, every $`B^s_{p,q}` with $`q < \infty` lies in $`b^s_{p,\infty}`.* -/
theorem MemBesov.memLittleBesov_of_ne_top (hp : p ≠ ∞) {u : 𝓢'(E, F)} {q : ℝ≥0∞}
    (hu : u.MemBesov φ s p q) (hq : q ≠ ∞) : u.MemLittleBesov φ s p := by
  have : Fact (1 ≤ max q 1) := ⟨le_max_right q 1⟩
  have hmax : max q 1 ≠ ∞ := (max_lt_iff.2 ⟨hq.lt_top, ENNReal.one_lt_top⟩).ne
  have hu' : u.MemBesov φ s p (max q 1) := hu.mono le_rfl (le_max_left q 1)
  exact ⟨_, TauCeti.BesovSpace.inclusion_le_top_mem_littleBesov hp le_rfl hmax hu'.toBesovSpace,
    by simp⟩

/-- *Strict order inclusion into little Besov spaces for $`1 \le p < \infty`.* For $`s' < s` and
_every_ fine index {lean}`q` (including $`q = \infty`), $`B^s_{p,q} \subseteq b^{s'}_{p,\infty}`. -/
theorem MemBesov.memLittleBesov_of_lt (hp : p ≠ ∞) {u : 𝓢'(E, F)} {s' : ℝ} {q : ℝ≥0∞}
    (hu : u.MemBesov φ s p q) (hs : s' < s) : u.MemLittleBesov φ s' p :=
  (hu.of_lt hs one_ne_zero).memLittleBesov_of_ne_top hp ENNReal.one_ne_top

/-- *$`B^s_{p,q} \subseteq c^{s - d/p}` for $`p, q < \infty`.* For $`1 \le p < \infty`, every
$`B^s_{p,q}` with $`q < \infty` lies in the little Hölder–Zygmund space
$`b^{s - d/p}_{\infty,\infty}`, where $`d = \dim E`: it lies in $`b^s_{p,\infty}`, which the
Bernstein embedding sends into $`b^{s - d/p}_{\infty,\infty}`. -/
theorem MemBesov.memLittleBesov_top (hp : p ≠ ∞) {u : 𝓢'(E, F)} {q : ℝ≥0∞}
    (hu : u.MemBesov φ s p q) (hq : q ≠ ∞) :
    u.MemLittleBesov φ (s - Module.finrank ℝ E * p.toReal⁻¹) ∞ := by
  simpa using (hu.memLittleBesov_of_ne_top hp hq).mono_exponent le_top

end Predicate

end TemperedDistribution

namespace SchwartzMap

/-- Every Schwartz function lies in every little Besov space $`b^s_{p,\infty}`
($`1 \le p \le \infty`). -/
theorem memLittleBesov (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : 𝓢(E, F)) :
    (f : 𝓢'(E, F)).MemLittleBesov φ s p :=
  ⟨toBesovSpaceCLM F φ s p ∞ f, TauCeti.BesovSpace.toBesovSpaceCLM_mem_littleBesov f,
    toDistr_toBesovSpaceCLM φ s p ∞ f⟩

end SchwartzMap

section DiracAndNonDensity

open Module

/-- *At the critical regularity $`s = -n(1 - 1/p)`, the Dirac mass does not lie in
$`b^s_{p,\infty}`* in positive dimension $`n \ge 1` ($`1 \le p \le \infty`): its weighted
Littlewood–Paley block norms for $`j \ge 1` are a nonzero constant independent of $`j`, whereas
$`\delta_0 \in B^s_{p,\infty}` by {name}`TemperedDistribution.memBesov_delta_zero`. -/
theorem TemperedDistribution.not_memLittleBesov_delta_zero [Nontrivial E]
    (φ : ContDiffBump (0 : E)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ (delta (0 : E)).MemLittleBesov φ (-(finrank ℝ E * (1 - p.toReal⁻¹))) p := by
  set m : ℝ := finrank ℝ E * (1 - p.toReal⁻¹)
  set f : ℕ → Lp ℂ p (volume : Measure E) :=
    fun j ↦ (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz j)).toLp p
  have hc : 0 < ‖f 1‖ :=
    φ.norm_toLp_fourierInv_inhomogeneousLittlewoodPaleySchwartz_pos 1
      (zero_lt_one.trans_le Fact.out).ne'
  have hconst (j : ℕ) : (2 : ℝ) ^ (-m * (j + 1 : ℕ)) * ‖f (j + 1)‖ = 2 ^ (-m) * ‖f 1‖ := by
    simpa [f, m, neg_add_cancel] using
      φ.rpow_mul_norm_toLp_fourierInv_inhomogeneousLittlewoodPaleySchwartz_succ (-m) j p
  intro hu
  obtain ⟨g, hg, ht, -⟩ := memLittleBesov_iff.1 hu
  have hgf : g = f := funext fun j ↦ Lp.toTemperedDistribution_injective
    (by dsimp only; rw [← hg j, littlewoodPaleyBlock_delta_zero_eq_toLp φ j p])
  rw [hgf] at ht
  have ht' : Tendsto (fun _ : ℕ ↦ (2 : ℝ) ^ (-m) * ‖f 1‖) atTop (𝓝 0) :=
    (ht.comp (tendsto_add_atTop_nat 1)).congr hconst
  have hzero : (2 : ℝ) ^ (-m) * ‖f 1‖ = 0 := tendsto_nhds_unique tendsto_const_nhds ht'
  linarith [mul_pos (Real.rpow_pos_of_pos two_pos (-m)) hc]

/-- *Exact little-Besov regularity of the Dirac mass.* On a finite-dimensional real inner product
space of positive dimension $`n \ge 1`, for every $`1 \le p \le \infty` (including $`p = \infty`),
$`\delta_0 \in b^s_{p,\infty}` if and only if $`s < -n(1 - 1/p)` (with $`1/\infty = 0`). -/
theorem TemperedDistribution.memLittleBesov_delta_zero_iff [Nontrivial E]
    (φ : ContDiffBump (0 : E)) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    (delta (0 : E)).MemLittleBesov φ s p ↔ s < -(finrank ℝ E * (1 - p.toReal⁻¹)) := by
  refine ⟨fun hu ↦ ?_, fun hs ↦ ?_⟩
  · by_contra! hle
    exact not_memLittleBesov_delta_zero φ p (hu.mono hle)
  · -- Below the critical exponent, `δ₀ ∈ B^s_{p,1}` so its weighted blocks tend to zero, and every
    -- block `𝓕⁻ ψⱼ` is already a Schwartz function (even at `p = ∞`).
    have h1 : (delta (0 : E)).MemBesov φ s p 1 :=
      (memBesov_delta_zero_iff φ one_ne_zero).2 (Or.inl hs)
    set v : TauCeti.BesovSpace ℂ φ s p 1 := h1.toBesovSpace
    refine memLittleBesov_iff.2 ⟨v.block, fun j ↦ ?_,
      TauCeti.BesovSpace.tendsto_rpow_mul_norm_block ENNReal.one_ne_top v, fun j ↦ ?_⟩
    · rw [← h1.toDistr_toBesovSpace, ← TauCeti.BesovSpace.coe_block]
    · refine subset_closure ⟨𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz j),
        Lp.toTemperedDistribution_injective ?_⟩
      dsimp only
      rw [TauCeti.BesovSpace.coe_block, h1.toDistr_toBesovSpace,
        littlewoodPaleyBlock_delta_zero_eq_toLp φ j p]

namespace TauCeti.BesovSpace

/-- *The constant $`1` does not lie in the little Hölder–Zygmund space $`c^s`* in positive
dimension, for every $`s : \mathbb{R}`, although it lies in $`\mathcal{C}^s` and its weighted blocks
vanish from $`j = 1` on: its zeroth block $`1 \in L^{\infty}` does not vanish at infinity, so it is
not an $`L^{\infty}` limit of Schwartz functions. -/
theorem one_notMem_littleBesov [Nontrivial E] (φ : ContDiffBump (0 : E)) (s : ℝ) :
    (1 : BesovSpace ℂ φ s ∞ ∞) ∉ littleBesov ℂ φ s ∞ := by
  intro h
  have h0 := (mem_littleBesov_iff.1 h).2 0
  rw [block_one_zero, ← BoundedContinuousFunction.toLpTop_one volume (𝕜 := ℂ),
    BoundedContinuousFunction.toLpTop_mem_closure_range_schwartz_toLp_top_iff] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- *The little Besov space is a proper subspace of $`B^s_{p,\infty}(E, F)`* for every smoothness
order $`s : \mathbb{R}` and every $`1 \le p \le \infty` whenever {lean}`E` and {lean}`F` are
nontrivial. -/
theorem littleBesov_ne_top [Nontrivial E] [Nontrivial F] (φ : ContDiffBump (0 : E)) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    littleBesov F φ s p ≠ ⊤ := by
  -- Shift `δ₀` from `-n (1 - 1/p)` to order `s` via `besselPotentialEquiv`, then embed `ℂ` as a
  -- complemented summand of `F` via Hahn–Banach.
  set s₀ : ℝ := -(finrank ℝ E * (1 - p.toReal⁻¹))
  let u₀ : BesovSpace ℂ φ s₀ p ∞ := (memBesov_delta_zero φ p).toBesovSpace
  have hu₀ : u₀ ∉ littleBesov ℂ φ s₀ p :=
    (memBesov_delta_zero φ p).toBesovSpace_mem_littleBesov_iff.not.2
      (not_memLittleBesov_delta_zero φ p)
  let u₁ : BesovSpace ℂ φ s p ∞ := besselPotentialEquiv ℂ φ p ∞ (s₀ - s) (by ring) u₀
  have hu₁ : u₁ ∉ littleBesov ℂ φ s p := by
    rwa [besselPotentialEquiv_mem_littleBesov_iff]
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  obtain ⟨ℓ, -, hℓv⟩ := exists_dual_vector (𝕜 := ℂ) v hvn
  let ι : ℂ →L[ℂ] F := ContinuousLinearMap.toSpanSingleton ℂ (((‖v‖ : ℂ)⁻¹) • v)
  have hcomp : ℓ.comp ι = ContinuousLinearMap.id ℂ ℂ := by
    ext1
    simp [ι, hℓv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hvn)]
  intro htop
  have hmem : postcomp φ s p ∞ ι u₁ ∈ littleBesov F φ s p := htop ▸ Submodule.mem_top
  have hback := postcomp_mem_littleBesov ℓ hmem
  rw [postcomp_postcomp, hcomp, postcomp_id, ContinuousLinearMap.id_apply] at hback
  exact hu₁ hback

/-- *Schwartz functions are NOT dense in $`B^s_{p,\infty}(E, F)`* in positive dimension with
nontrivial fiber, for any $`s \in \mathbb{R}` and any $`1 \le p \le \infty`: their closure in
$`B^s_{p,\infty}(E, F)` is the proper subspace $`b^s_{p,\infty}(E, F)`. -/
theorem _root_.SchwartzMap.not_denseRange_toBesovSpaceCLM_top [Nontrivial E] [Nontrivial F]
    (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ DenseRange (SchwartzMap.toBesovSpaceCLM (E := E) F φ s p ∞) := by
  rw [denseRange_iff_closure_range, ← coe_littleBesov]
  exact fun h ↦ littleBesov_ne_top (F := F) φ s p (SetLike.ext' h)

end TauCeti.BesovSpace

end DiracAndNonDensity
