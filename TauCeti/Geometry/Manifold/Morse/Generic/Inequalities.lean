/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.Band
public import TauCeti.Geometry.Manifold.Morse.Generic.Strong
public import TauCeti.Geometry.Manifold.Morse.Inequalities
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band
import TauCeti.Topology.Maps.Proper.Basic
import TauCeti.Topology.Maps.Proper.Metric
import scripts.DocRoles

set_option doc.verso true

/-!
# The band inequalities of a smooth function

Let $`f` be a smooth proper function on a boundaryless manifold $`M`, with no assumption on its
critical points, and write $`M_a = \{f \le a\}`. This file shows that the relative homology of the
sublevels at two regular values behaves as if $`f` were a Morse function.

Let $`c` range over finitely many regular values of $`f`. Since $`f` is proper, its critical values
form a closed set, so there is $`\delta > 0` such that the bands $`f^{-1}[c - \delta, c + \delta]`
contain no critical point of $`f`. Then there is a Morse function $`g` within $`\delta` of $`f` that
equals $`f` near these bands ({name}`ContMDiffMap.exists_isMorse_mem_ball_sub_compl`). The values
$`c` are regular for $`g` and $`g` has the same sublevels $`\{g \le c\} = \{f \le c\}`
({forward}`TauCeti.exists_isMorse_isRegularValue_sublevel_eq`). The Morse inequalities for $`g` then
give, for regular values $`a \le b` of $`f`:

* $`H_n(M_b, M_a; V)` is finitely generated for every finitely generated module $`V` over a
  noetherian ring, such as $`\mathbb{Z}` or a field
  ({forward}`TauCeti.finite_singularHomology_sublevelPair_of_contMDiff`), for instance whenever
  $`a < c < b` and $`c` is the only possible critical value of $`f` in $`[a, b]`
  ({forward}`TauCeti.finite_singularHomology_sublevelPair_of_criticalValue`);
* $`H_n(M_b, M_a)` vanishes above the dimension of $`M`, for any coefficients
  ({forward}`TauCeti.isZero_singularHomology_sublevelPair_of_contMDiff`), since the Morse index of
  every critical point of $`g` is at most that dimension.

Applied to the constant function $`0` on a compact manifold, whose sublevels at the regular values
$`-1` and $`1` are $`\emptyset` and $`M`, the first statement shows that the homology $`H_n(M; V)`
of a compact boundaryless manifold is finite-dimensional over a division ring
({forward}`TauCeti.finite_singularHomology_of_compactSpace`). Over a noetherian ring, finite
generation of $`H_n(M; V)` follows from the finite CW type of $`M`
({name (scope := "TauCeti.Geometry.Manifold.Morse.CWModel")}`TauCeti.FiniteCWType.of_isManifold` and
{name (scope := "TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType")}`TauCeti.finite_singularHomology_of_finiteCWType`);
for integral homology see
{name (scope := "TauCeti.Geometry.Manifold.Morse.CWModel")}`TauCeti.finite_singularHomology_int_of_isManifold`.

Over a division ring, these are the hypotheses of the Morse inequalities of a filtration
({module}`TauCeti.AlgebraicTopology.Singular.Sublevel`). Let $`M` be compact, so that every smooth
$`f` is proper and bounded. Cut the values of $`f` at regular values
$`s 0 \le s 1 \le \cdots \le s (N + 1)` with $`s 0 < f \le s (N + 1)`, write $`b_i = \dim H_i(M; V)`
and let $`c_i = \sum_j \dim H_i(M_{s (j + 1)}, M_{s j}; V)` collect the homology of the bands. Then
$`b` and $`c` satisfy the weak and strong Morse inequalities, Euler's equality, the Morse polynomial
identity $`\sum_i c_i t^i = \sum_i b_i t^i + (1 + t) Q(t)` with $`Q` having natural number
coefficients, and the lacunary principle.

For a Morse–Bott function the critical values are finite in number
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Family")}`TauCeti.IsMorseBottFamily.finite_image_criticalPoints`),
so there is a $`\mathbb{Z}`-indexed cut with one critical level in each band
({name}`TauCeti.exists_isCriticalBandCut_of_finite_image_criticalPoints`); reindexed, it is a cut as
above with each band a critical band
({name}`TauCeti.exists_monotone_isCriticalBand_of_finite_image_criticalPoints`). Once the homology
of each band is identified with the homology of the critical submanifolds of its level shifted by
their indices, with coefficients twisted by the orientations of their negative normal bundles, the
statements here give the Morse–Bott inequalities. The module
{module -checked}`TauCeti.Geometry.Manifold.Morse.Bott.Inequalities` does this when the negative
normal bundles have Thom classes, for instance when they are oriented, and
{module -checked}`TauCeti.Geometry.Manifold.Morse.Bott.TwistedInequalities` does it with twisted
coefficients over every field.

## Main results

* {forward}`TauCeti.exists_isMorse_isRegularValue_sublevel_eq`: a Morse function close to a proper
  $`f`, with the same sublevels as $`f` at finitely many regular values of $`f`.
* {forward}`TauCeti.finite_singularHomology_sublevelPair_of_contMDiff`,
  {forward}`TauCeti.finite_singularHomology_sublevelPair_of_criticalValue` and
  {forward}`TauCeti.isZero_singularHomology_sublevelPair_of_contMDiff`: finiteness of the relative
  homology of regular sublevels, and its vanishing above the dimension.
* {forward}`TauCeti.finite_singularHomology_of_compactSpace`: finiteness of the homology of a
  compact boundaryless manifold.
* {forward}`TauCeti.finrank_singularHomology_le_sum_sublevelPair_of_contMDiff`,
  {forward}`TauCeti.sum_range_neg_one_pow_mul_finrank_singularHomology_le_sum_sublevelPair_of_contMDiff`,
  {forward}`TauCeti.sum_range_neg_one_pow_mul_finrank_singularHomology_eq_sum_sublevelPair_of_contMDiff`,
  {forward}`TauCeti.exists_sum_range_monomial_sum_sublevelPair_eq_add_mul_of_contMDiff` and
  {forward}`TauCeti.finrank_singularHomology_eq_sum_sublevelPair_of_contMDiff`: the weak and strong
  inequalities, Euler's equality, the polynomial identity and the lacunary principle for the bands
  of a smooth function cut at regular values.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* R. Bott, _Lectures on Morse theory, old and new_, Bulletin of the American Mathematical
  Society 7 (1982), 331–358, Section 1.
* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5.
-/

public section

open CategoryTheory Limits Module Set Topology
open Polynomial (monomial)
open scoped ContDiff Manifold Polynomial

universe u v w

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {f : M → ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- If {lean}`g` stays within {lean}`δ` of a continuous {lean}`f` and agrees with {lean}`f` on the
band $`f^{-1}[c - \delta, c + \delta]`, which contains no critical point of {lean}`f`, then
{lean}`c` is a regular value of {lean}`g` and $`\{g \le c\} = \{f \le c\}`. -/
private theorem isRegularValue_and_sublevel_eq_of_eqOn {g : M → ℝ} {c δ : ℝ} (hf : Continuous f)
    (hgf : ∀ x, |g x - f x| < δ) (hgC : EqOn g f (f ⁻¹' Icc (c - δ) (c + δ)))
    (hreg : ∀ x, |f x - c| ≤ δ → x ∉ criticalPoints I f) :
    IsRegularValue I 𝓘(ℝ) g c ∧ {x | g x ≤ c} = {x | f x ≤ c} := by
  refine ⟨isRegularValue_iff_notMem_image_criticalPoints.2 ?_, ?_⟩
  · rintro ⟨x, hcrit, rfl⟩
    -- A critical point of `g` on the level lies in the open band `|f - c| < δ`, where `g = f`.
    obtain ⟨h₁, h₂⟩ := abs_sub_lt_iff.1 (hgf x)
    have hgf' : g =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem
      ((isOpen_Ioo.preimage hf).mem_nhds (show f x ∈ Ioo (g x - δ) (g x + δ) from
        ⟨by linarith, by linarith⟩)) fun y hy ↦ hgC (Ioo_subset_Icc_self hy)
    refine hreg x (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) ?_
    rw [mem_criticalPoints, ← Filter.EventuallyEq.mvfderiv_eq hgf']
    exact mem_criticalPoints.1 hcrit
  · ext x
    obtain ⟨h₁, h₂⟩ := abs_sub_lt_iff.1 (hgf x)
    simp only [mem_ofPred_eq]
    by_cases hx : f x ∈ Icc (c - δ) (c + δ)
    · rw [hgC hx]
    · -- Outside the band, `f` is more than `δ` away from `c`, so `g` stays on the same side.
      rcases not_and_or.1 hx with h | h <;> constructor <;> intro <;> push Not at h <;> linarith

/-- *A Morse function with the sublevels of {lean}`f` at regular values.* Let {lean}`f` be a smooth
proper function on a boundaryless manifold, $`\delta > 0` and {lean}`S` a finite set of regular
values of {lean}`f`. There is a Morse function $`g` within {lean}`δ` of {lean}`f` for which every
$`c \in S` is again a regular value, with the same sublevel $`\{g \le c\} = \{f \le c\}`. -/
theorem exists_isMorse_isRegularValue_sublevel_eq (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hp : IsProperMap f) {δ : ℝ} (hδ : 0 < δ) (S : Finset ℝ)
    (hS : ∀ c ∈ S, IsRegularValue I 𝓘(ℝ) f c) :
    ∃ g : M → ℝ, IsMorse I g ∧ (∀ x, |g x - f x| < δ) ∧
      ∀ c ∈ S, IsRegularValue I 𝓘(ℝ) g c ∧ {x | g x ≤ c} = {x | f x ≤ c} := by
  have : SigmaCompactSpace M := hp.sigmaCompactSpace
  -- The critical values form a closed set missing `S`, so it misses an `ε`-thickening of `S`,
  -- and we may take `ε ≤ δ`.
  have hT : IsClosed (f '' criticalPoints I f) :=
    hp.isClosedMap _ (isClosed_criticalPoints (hf.of_le (by simp)))
  obtain ⟨ε₀, hε₀, hε₀S⟩ := S.finite_toSet.isCompact.exists_thickening_subset_open
    hT.isOpen_compl fun c hc ↦ isRegularValue_iff_notMem_image_criticalPoints.1 (hS c hc)
  obtain ⟨ε, hε, hεδ, hεS⟩ : ∃ ε > 0, ε ≤ δ ∧ Metric.thickening ε (S : Set ℝ) ⊆
      (f '' criticalPoints I f)ᶜ :=
    ⟨min ε₀ δ, lt_min hε₀ hδ, min_le_right _ _,
      (Metric.thickening_mono (min_le_left _ _) _).trans hε₀S⟩
  have hnotcrit : ∀ c ∈ S, ∀ x, |f x - c| ≤ ε / 2 → x ∉ criticalPoints I f :=
    fun c hc x hx hcrit ↦ hεS (Metric.mem_thickening_iff.2 ⟨c, hc,
      by rw [Real.dist_eq]; linarith⟩) ⟨x, hcrit, rfl⟩
  -- So `f` is Morse on the closed bands `f⁻¹[c - ε/2, c + ε/2]`, having no critical point there.
  let C : Set M := ⋃ c ∈ S, f ⁻¹' Icc (c - ε / 2) (c + ε / 2)
  have hfC : IsMorseOn I f C := by
    refine isMorseOn_iff_criticalPoints.2 ⟨hf.contMDiffOn, fun x hx hcrit ↦ ?_⟩
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
    exact absurd hcrit (hnotcrit c hc x (abs_sub_le_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩))
  -- A Morse approximation within `ε/2` of `f` which agrees with `f` near the bands.
  obtain ⟨g, -, hg, hgf, hgs⟩ := ContMDiffMap.exists_isMorse_mem_ball_sub_compl ⟨f, hf⟩
    ContMDiffMap.StrongCkControl.empty continuous_const (fun _ ↦ half_pos hε)
    (isClosed_biUnion_finset fun c _ ↦ isClosed_Icc.preimage hf.continuous) hfC
  have hgC : EqOn g f C := fun x hx ↦
    sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun y ↦ g y - f y) fun h ↦ hgs h hx)
  exact ⟨g, hg, fun x ↦ (hgf x).trans_le (by linarith),
    fun c hc ↦ isRegularValue_and_sublevel_eq_of_eqOn hf.continuous hgf
    (hgC.mono (subset_biUnion_of_mem (u := fun c ↦ f ⁻¹' Icc (c - ε / 2) (c + ε / 2)) hc))
    (hnotcrit c hc)⟩

/-- A Morse function with compact band $`g^{-1}[a, b]` and the sublevels of a proper {lean}`f` at
two regular values $`a \le b`. -/
private theorem exists_isMorse_sublevelPair_eq (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hp : IsProperMap f)
    {a b : ℝ} (hab : a ≤ b) (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b) :
    ∃ g : M → ℝ, IsMorse I g ∧ IsCompact (g ⁻¹' Icc a b) ∧ IsRegularValue I 𝓘(ℝ) g a ∧
      IsRegularValue I 𝓘(ℝ) g b ∧ sublevelPair g hab = sublevelPair f hab := by
  classical
  obtain ⟨g, hg, hgf, hgS⟩ := exists_isMorse_isRegularValue_sublevel_eq hf hp one_pos {a, b}
    (by simp [ha, hb])
  obtain ⟨hga, hla⟩ := hgS a (by simp)
  obtain ⟨hgb, hlb⟩ := hgS b (by simp)
  -- `g` is proper, being within distance `1` of `f`.
  have hcompact : IsCompact (g ⁻¹' Icc a b) :=
    (hp.of_dist_le hg.contMDiff.continuous (C := 1) fun x ↦ by
      rw [Real.dist_eq, abs_sub_comm]; exact (hgf x).le).isCompact_preimage isCompact_Icc
  exact ⟨g, hg, hcompact, hga, hgb, TopPair.ofInclusion_congr (X := TopCat.of M) _ _ hla hlb⟩

/-- *Finiteness of the homology of regular sublevels.* Let {lean}`f` be a smooth proper function on
a boundaryless manifold and $`a \le b` regular values of {lean}`f`. Then the relative singular
homology $`H_n(\{f \le b\}, \{f \le a\}; V)` with coefficients in a finitely generated module
{lean}`V` over a noetherian ring is finitely generated. -/
theorem finite_singularHomology_sublevelPair_of_contMDiff {k : Type u} [Ring k]
    [IsNoetherianRing k] (V : ModuleCat.{u} k) [Module.Finite k V] (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hp : IsProperMap f) {a b : ℝ} (hab : a ≤ b) (ha : IsRegularValue I 𝓘(ℝ) f a)
    (hb : IsRegularValue I 𝓘(ℝ) f b) (n : ℕ) :
    Module.Finite k ((sublevelPair f hab).singularHomology V n : ModuleCat k) := by
  obtain ⟨g, hg, hcompact, hga, hgb, hgf⟩ := exists_isMorse_sublevelPair_eq hf hp hab ha hb
  rw [← hgf]
  exact hg.finite_singularHomology_sublevelPair V hab hcompact hga hgb n

variable (I M) in
include I in
/-- *Finiteness of the homology of a compact manifold.* The singular homology of a compact
boundaryless manifold, with coefficients in a finite-dimensional module {lean}`V` over a division
ring, is finite-dimensional in every degree. -/
theorem finite_singularHomology_of_compactSpace [CompactSpace M] {k : Type u} [DivisionRing k]
    (V : ModuleCat.{u} k) [Module.Finite k V] (n : ℕ) :
    Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj V).obj
      (TopCat.of M)) :=
  -- Apply the finiteness of the homology of regular sublevels to the constant function `0`,
  -- whose sublevels `{0 ≤ -1} = ∅` and `{0 ≤ 1} = M` are cut at the regular values `±1`.
  have hreg (c : ℝ) (hc : c ≠ 0) : IsRegularValue I 𝓘(ℝ) (fun _ : M ↦ (0 : ℝ)) c :=
    isRegularValue_of_notMem_range fun ⟨_, hx⟩ ↦ hc hx.symm
  have := finite_singularHomology_sublevelPair_of_contMDiff V contMDiff_const
    continuous_const.isProperMap (neg_one_lt_zero.trans zero_lt_one).le
    (hreg _ (neg_ne_zero.2 one_ne_zero)) (hreg _ one_ne_zero) n
  Module.Finite.equiv (singularHomologyIsoSublevelPair (f := fun _ : M ↦ (0 : ℝ))
    (neg_one_lt_zero.trans zero_lt_one).le (fun _ ↦ neg_one_lt_zero) (fun _ ↦ zero_le_one) V
    n).symm.toLinearEquiv

/-- *Finiteness of the homology of a band with one critical value.* Let {lean}`f` be a smooth proper
function on a boundaryless manifold and $`a < c < b` such that {lean}`c` is the only possible
critical value of {lean}`f` in $`[a, b]`. Then {lean}`a` and {lean}`b` are regular values, so the
relative singular homology $`H_n(\{f \le b\}, \{f \le a\}; V)` with coefficients in a finitely
generated module {lean}`V` over a noetherian ring is finitely generated. -/
theorem finite_singularHomology_sublevelPair_of_criticalValue {k : Type u} [Ring k]
    [IsNoetherianRing k] (V : ModuleCat.{u} k) [Module.Finite k V] (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hp : IsProperMap f) {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) (n : ℕ) :
    Module.Finite k ((sublevelPair f (hac.trans hcb).le).singularHomology V n : ModuleCat k) := by
  have hband : IsCriticalBand I f a b :=
    ⟨hp.isCompact_preimage isCompact_Icc, c, ⟨hac, hcb⟩, hcrit⟩
  exact finite_singularHomology_sublevelPair_of_contMDiff V hf hp hband.lt.le
    hband.isRegularValue_left hband.isRegularValue_right n

/-- *Vanishing of the homology of regular sublevels above the dimension.* Let {lean}`f` be a smooth
proper function on a boundaryless manifold and $`a \le b` regular values of {lean}`f`. Then the
relative singular homology $`H_n(\{f \le b\}, \{f \le a\}; R)` vanishes for $`n > \dim M`, for every
coefficient object {lean}`R` of an abelian category with coproducts. -/
theorem isZero_singularHomology_sublevelPair_of_contMDiff {C : Type v} [Category.{w} C]
    [HasCoproducts.{u} C] [Abelian C] (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hp : IsProperMap f) {a b : ℝ}
    (hab : a ≤ b) (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b) (R : C)
    {n : ℕ} (hn : finrank ℝ E < n) : IsZero ((sublevelPair f hab).singularHomology R n) := by
  obtain ⟨g, hg, hcompact, hga, hgb, hgf⟩ := exists_isMorse_sublevelPair_eq hf hp hab ha hb
  rw [← hgf]
  exact hg.isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_le hab hcompact hga hgb
    (fun _ _ ↦ manifoldMorseIndex_le_finrank) R hn

/-! ### The inequalities for the bands of a smooth function -/

section Filtration

variable [CompactSpace M] {k : Type u} [DivisionRing k] (V : ModuleCat.{u} k) [Module.Finite k V]
  (hf : ContMDiff I 𝓘(ℝ) ∞ f) {s : ℕ → ℝ} (hs : Monotone s) {N : ℕ}
  (hs₀ : ∀ x, s 0 < f x) (hsN : ∀ x, f x ≤ s (N + 1))
  (hreg : ∀ j ≤ N, IsRegularValue I 𝓘(ℝ) f (s (j + 1)))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
include hs₀ hreg in
/-- Every cut value {lean}`s j` is regular: {lean}`s 0` is below all values of {lean}`f`. -/
private theorem isRegularValue_cut {j : ℕ} (hj : j ≤ N + 1) : IsRegularValue I 𝓘(ℝ) f (s j) := by
  rcases j with _ | j
  · exact isRegularValue_of_notMem_range fun ⟨x, hx⟩ ↦ (hs₀ x).ne' hx
  · exact hreg j (by lia)

include hf hs₀ hreg in
/-- The bands of {lean}`f` cut at regular values have finite-dimensional homology. -/
private theorem finite_band (j : ℕ) (hj : j ≤ N) (i : ℕ) :
    Module.Finite k ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k) :=
  finite_singularHomology_sublevelPair_of_contMDiff V hf hf.continuous.isProperMap
    (hs j.le_succ) (isRegularValue_cut hs₀ hreg (by lia)) (isRegularValue_cut hs₀ hreg (by lia)) i

omit [Module.Finite k V] in
include hf hs₀ hreg in
/-- The bands of {lean}`f` cut at regular values have no homology above the dimension of {lean}`M`.
-/
private theorem isZero_band (j : ℕ) (hj : j ≤ N) {i : ℕ} (hi : finrank ℝ E < i) :
    IsZero ((sublevelPair f (hs j.le_succ)).singularHomology V i) :=
  isZero_singularHomology_sublevelPair_of_contMDiff hf hf.continuous.isProperMap (hs j.le_succ)
    (isRegularValue_cut hs₀ hreg (by lia)) (isRegularValue_cut hs₀ hreg (by lia)) V hi

include hf hs₀ hsN hreg

/-- *The weak inequalities for the bands of a smooth function.* Let {lean}`f` be a smooth function
on a compact boundaryless manifold, and cut its values at regular values
$`s 0 \le s 1 \le \cdots \le s (N + 1)` with $`s 0 < f \le s (N + 1)`. Then $`\dim H_i(M; V)` is at
most the sum of the dimensions of the homology $`H_i(\{f \le s (j + 1)\}, \{f \le s j\}; V)` of the
bands. -/
theorem finrank_singularHomology_le_sum_sublevelPair_of_contMDiff (i : ℕ) :
    finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj V).obj
        (TopCat.of M)) ≤
      ∑ j ∈ Finset.range (N + 1),
        finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k) :=
  finrank_singularHomology_le_sum_sublevelPair hs hs₀ hsN V i
    fun j hj ↦ finite_band V hf hs hs₀ hreg j hj i

/-- *The strong inequalities for the bands of a smooth function.* Let {lean}`f` be a smooth function
on a compact boundaryless manifold, and cut its values at regular values
$`s 0 \le s 1 \le \cdots \le s (N + 1)` with $`s 0 < f \le s (N + 1)`. Write $`b_i = \dim H_i(M; V)`
and $`c_i` for the sum of the dimensions of the homology
$`H_i(\{f \le s (j + 1)\}, \{f \le s j\}; V)` of the bands. Then
$`b_n - b_{n-1} + \cdots \pm b_0 \le c_n - c_{n-1} + \cdots \pm c_0`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_le_sum_sublevelPair_of_contMDiff
    (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) *
        finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj V).obj
          (TopCat.of M)) ≤
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * ((∑ j ∈ Finset.range (N + 1),
        finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k) : ℕ) :
          ℤ) :=
  sum_range_neg_one_pow_mul_finrank_singularHomology_le_sum_sublevelPair hs hs₀ hsN V
    (fun j hj ↦ finite_band V hf hs hs₀ hreg j hj) n

/-- *Euler's equality for the bands of a smooth function.* Let {lean}`f` be a smooth function on a
compact boundaryless manifold, and cut its values at regular values
$`s 0 \le s 1 \le \cdots \le s (N + 1)` with $`s 0 < f \le s (N + 1)`. Write $`b_i = \dim H_i(M; V)`
and $`c_i` for the sum of the dimensions of the homology
$`H_i(\{f \le s (j + 1)\}, \{f \le s j\}; V)` of the bands. Then
$`\sum_{i=0}^n (-1)^i b_i = \sum_{i=0}^n (-1)^i c_i` for every $`n \ge \dim M`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_eq_sum_sublevelPair_of_contMDiff
    {n : ℕ} (hn : finrank ℝ E ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
        finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj V).obj
          (TopCat.of M)) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * ((∑ j ∈ Finset.range (N + 1),
        finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k) : ℕ) :
          ℤ) :=
  sum_range_neg_one_pow_mul_finrank_singularHomology_eq_sum_sublevelPair hs hs₀ hsN V
    (fun j hj ↦ finite_band V hf hs hs₀ hreg j hj) fun j hj ↦
      isZero_band V hf hs hs₀ hreg j hj (by lia)

/-- *The Morse polynomial identity for the bands of a smooth function.* Let {lean}`f` be a smooth
function on a compact boundaryless manifold, and cut its values at regular values
$`s 0 \le s 1 \le \cdots \le s (N + 1)` with $`s 0 < f \le s (N + 1)`. Write $`b_i = \dim H_i(M; V)`
and $`c_i` for the sum of the dimensions of the homology
$`H_i(\{f \le s (j + 1)\}, \{f \le s j\}; V)` of the bands. For every $`n \ge \dim M`,
$`\sum_{i=0}^n c_i t^i = \sum_{i=0}^n b_i t^i + (1 + t) Q(t)` for a polynomial $`Q` with natural
number coefficients. For $`i < n` the coefficient of $`t^i` in $`Q` is the sum over $`j < N` of the
ranks of the connecting maps
$`H_{i+1}(\{f \le s (j + 2)\}, \{f \le s (j + 1)\}) \longrightarrow H_i(\{f \le s (j + 1)\}, \{f \le s 0\})`
of the triples of sublevels, and for $`i \ge n` it is zero. -/
theorem exists_sum_range_monomial_sum_sublevelPair_eq_add_mul_of_contMDiff {n : ℕ}
    (hn : finrank ℝ E ≤ n) :
    ∃ Q : ℕ[X], ∑ i ∈ Finset.range (n + 1), monomial i (∑ j ∈ Finset.range (N + 1),
          finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k)) =
        ∑ i ∈ Finset.range (n + 1), monomial i
          (finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj V).obj
            (TopCat.of M))) + (1 + Polynomial.X) * Q ∧
      (∀ i < n, Q.coeff i = ∑ j ∈ Finset.range N, finrank k (LinearMap.range
        ((TopTriple.ofInclusions (X := TopCat.of M) (sublevel_mono f (hs (Nat.zero_le (j + 1))))
          (sublevel_mono f (hs (j + 1).le_succ))).singularHomologyδ V (i + 1) i rfl).hom)) ∧
      ∀ i, n ≤ i → Q.coeff i = 0 :=
  exists_sum_range_monomial_sum_sublevelPair_eq_add_mul hs hs₀ hsN V
    (fun j hj ↦ finite_band V hf hs hs₀ hreg j hj) fun j hj ↦
      isZero_band V hf hs hs₀ hreg j hj (by lia)

/-- *The lacunary principle for the bands of a smooth function.* Let {lean}`f` be a smooth function
on a compact boundaryless manifold, and cut its values at regular values
$`s 0 \le s 1 \le \cdots \le s (N + 1)` with $`s 0 < f \le s (N + 1)`. Write $`c_i` for the sum of
the dimensions of the homology $`H_i(\{f \le s (j + 1)\}, \{f \le s j\}; V)` of the bands. If of any
two consecutive $`c_i` one vanishes, then $`\dim H_n(M; V) = c_n` for every {lean}`n`. -/
theorem finrank_singularHomology_eq_sum_sublevelPair_of_contMDiff
    (hc : ∀ i, ∑ j ∈ Finset.range (N + 1),
        finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V i : ModuleCat k) = 0 ∨
      ∑ j ∈ Finset.range (N + 1),
        finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V (i + 1) : ModuleCat k) = 0)
    (n : ℕ) :
    finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj V).obj
        (TopCat.of M)) =
      ∑ j ∈ Finset.range (N + 1),
        finrank k ((sublevelPair f (hs j.le_succ)).singularHomology V n : ModuleCat k) :=
  finrank_singularHomology_eq_sum_sublevelPair hs hs₀ hsN V
    (fun j hj ↦ finite_band V hf hs hs₀ hreg j hj) hc n

end Filtration

end TauCeti
