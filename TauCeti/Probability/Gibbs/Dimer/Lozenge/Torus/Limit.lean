/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Torus.Slope
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.LocalLimit
public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Boltzmann
public import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Window
import scripts.DocRoles

set_option doc.verso true

/-!
# Torus limits are translation-invariant Gibbs measures

Let the torus sizes $`n_1`, $`n_2` tend to infinity, and let $`\mu_k` be the uniform measure
$`\mu^{(a,b)}_{n_1,n_2}` on the torus tilings with an attainable height change $`(a, b)`, all
depending on $`k`. If the $`\mu_k` converge locally around the origin to a measure $`\nu`, that is,
the masses of all cylinders under $`\mu_k` converge to their masses under $`\nu`, then $`\nu` is a
translation-invariant lozenge Gibbs measure
({forward}`TauCeti.mem_lozengeGibbsInvariant_of_localConvergence_torusHeightMeasure`); the existence
of such a $`\nu` is not proved here. Every finite window fits in a box
$`[c, c + n_1 - 1) \times [d, d + n_2 - 1)` once the torus is large enough, and then the cylinder
identities of lozenge Gibbs measures hold for it exactly
({name}`TauCeti.torusHeightMeasure_cylinder_eq`), so they pass to the limit
({name}`TauCeti.isLozengeGibbs_of_localConvergence_of_eventually`); the torus measures are
translation invariant, and so is the limit
({name}`TauCeti.vaddInvariantMeasure_of_localConvergence`).

For $`(s, t)` in the closed slope triangle this applies to
$`\mu^{s,t}_n = \mu^{(\lfloor ns\rfloor,\lfloor nt\rfloor)}_{n,n}` along any $`n = \varphi k`
tending to infinity ({forward}`TauCeti.mem_lozengeGibbsInvariant_of_localConvergence_torusMeasure`).
The slope of the limit is $`(s, t)`
({forward}`TauCeti.lozengeSlope_eq_of_localConvergence_torusMeasure`): the two slope coordinates are
cylinder masses, and the slopes of $`\mu^{s,t}_n` tend to $`(s, t)`. Since cylinders are clopen,
every weak limit point (cluster point) of $`(\mu^{s,t}_n)_n` gives such cylinder limits along a
filter, so it lies in $`\mathcal{G}_{\mathrm{inv}}` and has slope $`(s, t)`
({forward}`TauCeti.mem_lozengeGibbsInvariant_and_lozengeSlope_eq_of_mapClusterPt_torusMeasure`). The
space of probability measures on the compact space {forward_lean (ns := TauCeti)}`TriEdge → Bool` is
weakly compact, so a weak limit point exists, and the fibre of $`\mathcal{G}_{\mathrm{inv}}` over
every $`(s, t)` of the closed slope triangle is nonempty
({forward}`TauCeti.exists_mem_lozengeGibbsInvariant_lozengeSlope_eq`); with
{name}`TauCeti.isCompact_setOf_mem_lozengeGibbsInvariant_lozengeSlope_eq` and
{name}`TauCeti.convex_setOf_mem_lozengeGibbsInvariant_lozengeSlope_eq` it is nonempty, compact and
convex. Ergodicity of the limit is not asserted.

The same holds for the Boltzmann measures $`\mu^w_{n_1,n_2}` of positive type weights
$`w(e) = t(k(e))` on all torus tilings: they are mixtures of the measures $`\mu^{(a,b)}_{n_1,n_2}`,
so they satisfy the same cylinder identities ({name}`TauCeti.torusBoltzmannMeasure_cylinder_eq`),
and their local limits and weak limit points as $`n_1, n_2 \to \infty` are translation-invariant
lozenge Gibbs measures
({forward}`TauCeti.mem_lozengeGibbsInvariant_of_localConvergence_torusBoltzmannMeasure`,
{forward}`TauCeti.mem_lozengeGibbsInvariant_of_mapClusterPt_torusBoltzmannMeasure`).

## Main statements

* {forward}`TauCeti.mem_lozengeGibbsInvariant_of_localConvergence_torusHeightMeasure`: a local limit
  of the torus measures $`\mu^{(a,b)}_{n_1,n_2}` with $`n_1, n_2 \to \infty` is an invariant lozenge
  Gibbs measure.
* {forward}`TauCeti.mem_lozengeGibbsInvariant_of_localConvergence_torusMeasure`,
  {forward}`TauCeti.lozengeSlope_eq_of_localConvergence_torusMeasure`: a local limit of
  $`\mu^{s,t}_{\varphi k}` with $`\varphi k \to \infty` is an invariant lozenge Gibbs measure of
  slope $`(s, t)`.
* {forward}`TauCeti.mem_lozengeGibbsInvariant_and_lozengeSlope_eq_of_mapClusterPt_torusMeasure`: so
  is every weak limit point of $`(\mu^{s,t}_n)_n`.
* {forward}`TauCeti.exists_mem_lozengeGibbsInvariant_lozengeSlope_eq`: for every $`(s, t)` in the
  closed slope triangle there is an invariant lozenge Gibbs probability measure of slope $`(s, t)`.
* {forward}`TauCeti.mem_lozengeGibbsInvariant_of_localConvergence_torusBoltzmannMeasure`,
  {forward}`TauCeti.mem_lozengeGibbsInvariant_of_mapClusterPt_torusBoltzmannMeasure`: local limits
  and weak limit points of the torus Boltzmann measures $`\mu^w_{n_1,n_2}` of type weights with
  $`n_1, n_2 \to \infty` are invariant lozenge Gibbs measures.

## References

* R. Kenyon, _Lectures on dimers_, IAS/Park City Math. Ser. 16 (2009), Section 5.4.
* R. Kenyon, A. Okounkov, S. Sheffield, _Dimers and amoebae_, Ann. of Math. 163 (2006),
  Theorem 2.1 (the existence part).
-/

public section

open MeasureTheory Set Filter Topology SymbolicDynamics

namespace TauCeti

/-- Once the torus sizes are large, a finite window {lean}`E` lies in a box
$`[c, c + n_1 - 1) \times [d, d + n_2 - 1)`, for one $`c` and $`d`. -/
private theorem exists_eventually_mem_box {ι : Type*} {l : Filter ι} {n₁ n₂ : ι → ℕ}
    (hn₁ : Tendsto n₁ l atTop) (hn₂ : Tendsto n₂ l atTop) (E : Finset TriEdge) :
    ∃ c d : ℤ, ∀ᶠ k in l, ∀ e ∈ E,
      c ≤ e.v.1 ∧ e.v.1 < c + n₁ k - 1 ∧ d ≤ e.v.2 ∧ e.v.2 < d + n₂ k - 1 := by
  -- A bound `R` on the coordinates of the initial vertices of the edges of `E`.
  set R : ℕ := E.sup fun e => e.v.1.natAbs + e.v.2.natAbs
  have hR : ∀ e ∈ E, e.v.1.natAbs + e.v.2.natAbs ≤ R := fun e he =>
    Finset.le_sup (f := fun e => e.v.1.natAbs + e.v.2.natAbs) he
  refine ⟨-R, -R, ?_⟩
  filter_upwards [hn₁.eventually_ge_atTop (2 * R + 2), hn₂.eventually_ge_atTop (2 * R + 2)]
    with k h₁ h₂ e he
  have := hR e he
  omega

/-- A local limit of measures $`\mu k` with torus sizes $`n_1 k`, $`n_2 k` tending to infinity is a
translation-invariant lozenge Gibbs measure if the $`\mu k` are translation invariant, eventually
probability measures, carried by plane tilings, and satisfy the cylinder identities of lozenge Gibbs
measures on windows in a box $`[c, c + n_1 k - 1) \times [d, d + n_2 k - 1)`. -/
private theorem mem_lozengeGibbsInvariant_of_localConvergence_of_cylinder_eq {ι : Type*}
    {l : Filter ι} [l.NeBot] {n₁ n₂ : ι → ℕ} (hn₁ : Tendsto n₁ l atTop)
    (hn₂ : Tendsto n₂ l atTop) {μ : ι → Measure (TriEdge → Bool)}
    [∀ k, VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (μ k)]
    (hprob : ∀ᶠ k in l, IsProbabilityMeasure (μ k))
    (htil : ∀ k, μ k {ω | ¬IsTiling univ {e | ω e = true}} = 0)
    (hcyl : ∀ k {F E : Finset TriEdge} {ω ω' : TriEdge → Bool},
      IsTiling univ {e | ω e = true} → IsTiling univ {e | ω' e = true} →
      (∀ e ∉ F, ω e = ω' e) →
      (∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) →
      ∀ {c d : ℤ},
        (∀ e ∈ E, c ≤ e.v.1 ∧ e.v.1 < c + n₁ k - 1 ∧ d ≤ e.v.2 ∧ e.v.2 < d + n₂ k - 1) →
        μ k {η | ∀ e ∈ E, η e = ω e} = μ k {η | ∀ e ∈ E, η e = ω' e})
    {ν : Measure (TriEdge → Bool)} (hν : LocalConvergence l μ (fun _ => 0) ν) :
    ν ∈ lozengeGibbsInvariant := by
  have hG : IsLozengeGibbs ν := by
    refine isLozengeGibbs_of_localConvergence_of_eventually hprob (.of_forall htil)
      (fun F E ω ω' hω hω' hF hE => ?_) hν
    obtain ⟨c, d, hbox⟩ := exists_eventually_mem_box hn₁ hn₂ E
    exact hbox.mono fun k hk => hcyl k hω hω' hF hE hk
  have := hG.isProbabilityMeasure
  exact mem_lozengeGibbsInvariant_iff.2 ⟨hG, vaddInvariantMeasure_of_localConvergence hν⟩

/-- *Torus limits are invariant lozenge Gibbs measures.* If the torus sizes {lean}`n₁`, {lean}`n₂`
tend to infinity, the height changes $`(a, b)` are eventually attainable, and the torus measures
$`\mu^{(a,b)}_{n_1,n_2}` converge locally around the origin to {lean}`ν`, then {lean}`ν` is a
translation-invariant lozenge Gibbs measure. -/
theorem mem_lozengeGibbsInvariant_of_localConvergence_torusHeightMeasure {ι : Type*}
    {l : Filter ι} [l.NeBot] {n₁ n₂ a b : ι → ℕ} (hn₁ : Tendsto n₁ l atTop)
    (hn₂ : Tendsto n₂ l atTop) (hab : ∀ᶠ k in l, n₂ k * a k + n₁ k * b k ≤ n₁ k * n₂ k)
    {ν : Measure (TriEdge → Bool)}
    (hν : LocalConvergence l (fun k => torusHeightMeasure (n₁ k) (n₂ k) (a k) (b k))
      (fun _ => 0) ν) :
    ν ∈ lozengeGibbsInvariant := by
  refine mem_lozengeGibbsInvariant_of_localConvergence_of_cylinder_eq hn₁ hn₂ ?_
    (fun k => torusHeightMeasure_setOf_not_isTiling _ _ _ _)
    (fun _ => torusHeightMeasure_cylinder_eq) hν
  filter_upwards [hab, hn₁.eventually_gt_atTop 0, hn₂.eventually_gt_atTop 0] with k hk h₁ h₂
  exact isProbabilityMeasure_torusHeightMeasure h₁ h₂ hk

/-- *Torus limits of slope $`(s, t)` are invariant lozenge Gibbs measures.* For $`(s, t)` in the
closed slope triangle, a {lean}`φ` tending to infinity along a filter {lean}`l`, and a measure
{lean}`ν` to which the $`\mu^{s,t}_{\varphi k}` converge locally around the origin along {lean}`l`,
{lean}`ν` is a translation-invariant lozenge Gibbs measure. -/
theorem mem_lozengeGibbsInvariant_of_localConvergence_torusMeasure {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t ≤ 1) {ι : Type*} {l : Filter ι} [l.NeBot] {φ : ι → ℕ}
    (hφ : Tendsto φ l atTop) {ν : Measure (TriEdge → Bool)}
    (hν : LocalConvergence l (fun k => torusMeasure (φ k) s t) (fun _ => 0) ν) :
    ν ∈ lozengeGibbsInvariant := by
  simp_rw [torusMeasure_def] at hν
  exact mem_lozengeGibbsInvariant_of_localConvergence_torusHeightMeasure hφ hφ
    (Eventually.of_forall fun k =>
      mul_natFloor_add_mul_natFloor_le_mul_self_of_add_le_one (φ k) hs ht hst) hν

/-- *Torus limits of slope $`(s, t)` have slope $`(s, t)`.* For $`(s, t)` in the closed slope
triangle, a {lean}`φ` tending to infinity along a filter {lean}`l`, and a measure {lean}`ν` to which
the $`\mu^{s,t}_{\varphi k}` converge locally around the origin along {lean}`l`, the slope of
{lean}`ν` is $`(s, t)`. -/
theorem lozengeSlope_eq_of_localConvergence_torusMeasure {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ 1) {ι : Type*} {l : Filter ι} [l.NeBot] {φ : ι → ℕ} (hφ : Tendsto φ l atTop)
    {ν : Measure (TriEdge → Bool)}
    (hν : LocalConvergence l (fun k => torusMeasure (φ k) s t) (fun _ => 0) ν) :
    lozengeSlope ν = (s, t) := by
  have hG := mem_lozengeGibbsInvariant_of_localConvergence_torusMeasure hs ht hst hφ hν
  have := (mem_lozengeGibbsInvariant_iff.1 hG).1.isProbabilityMeasure
  -- The slope coordinates are the masses of the cylinders on a single edge.
  have hedge : ∀ k : Fin 3, Tendsto (fun n => lozengeEdgeDensity (torusMeasure (φ n) s t) k)
      l (𝓝 (lozengeEdgeDensity ν k)) := fun k => by
    have hcyl : {ω : TriEdge → Bool | ω ⟨0, k⟩ = true} =
        {η | ∀ e ∈ ({⟨0, k⟩} : Finset TriEdge), η e = (fun _ => true) e} := by
      simp
    simp only [lozengeEdgeDensity_def, measureReal_def, hcyl]
    exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp (localConvergence_zero_iff.1 hν _ _)
  have hslope : Tendsto (fun n => lozengeSlope (torusMeasure (φ n) s t)) l
      (𝓝 (lozengeSlope ν)) :=
    (Prod.tendsto_iff _ _).2 ⟨by simpa using hedge 0, by simpa using hedge 1⟩
  exact tendsto_nhds_unique hslope ((tendsto_lozengeSlope_torusMeasure hs ht hst).comp hφ)

/-! ### Weak limit points -/

/-- A weak limit point {lean}`ν` of probability measures $`\mu k` along {lean}`l` that eventually
equal the measures $`m(k)` is a local limit around the origin of the $`m(k)` along an ultrafilter
finer than {lean}`l`, since cylinders are clopen. -/
private theorem exists_ultrafilter_localConvergence_of_mapClusterPt {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure (TriEdge → Bool)} {m : ι → Measure (TriEdge → Bool)}
    (hμ : ∀ᶠ k in l, (μ k : Measure (TriEdge → Bool)) = m k)
    {ν : ProbabilityMeasure (TriEdge → Bool)} (hν : MapClusterPt ν l μ) :
    ∃ U : Ultrafilter ι, ↑U ≤ l ∧ LocalConvergence (U : Filter ι) m (fun _ => 0) ν := by
  obtain ⟨U, hU, hT⟩ := mapClusterPt_iff_ultrafilter.1 hν
  have hloc := localConvergence_zero_iff.1 (localConvergence_zero_iff_tendsto.2 hT)
  refine ⟨U, hU, localConvergence_zero_iff.2 fun E σ => (hloc E σ).congr' ?_⟩
  filter_upwards [hμ.filter_mono hU] with k hk
  rw [hk]

/-- *Weak limit points of torus measures are invariant Gibbs measures of slope $`(s, t)`.* For
$`(s, t)` in the closed slope triangle, let $`\mu_n` be probability measures equal to $`\mu^{s,t}_n`
for all large $`n`. Every weak limit point {lean}`ν` of $`(\mu_n)_n` is a translation-invariant
lozenge Gibbs measure of slope $`(s, t)`: along an ultrafilter of large $`n` on which
$`\mu_n \to \nu`, the masses of the clopen cylinders converge. -/
theorem mem_lozengeGibbsInvariant_and_lozengeSlope_eq_of_mapClusterPt_torusMeasure {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) {μ : ℕ → ProbabilityMeasure (TriEdge → Bool)}
    (hμ : ∀ᶠ n in atTop, (μ n : Measure (TriEdge → Bool)) = torusMeasure n s t)
    {ν : ProbabilityMeasure (TriEdge → Bool)} (hν : MapClusterPt ν atTop μ) :
    (ν : Measure (TriEdge → Bool)) ∈ lozengeGibbsInvariant ∧
      lozengeSlope (ν : Measure (TriEdge → Bool)) = (s, t) := by
  obtain ⟨U, hU, hloc⟩ := exists_ultrafilter_localConvergence_of_mapClusterPt hμ hν
  have hφ : Tendsto (fun n : ℕ => n) (U : Filter ℕ) atTop := tendsto_id.mono_left hU
  exact ⟨mem_lozengeGibbsInvariant_of_localConvergence_torusMeasure hs ht hst hφ hloc,
    lozengeSlope_eq_of_localConvergence_torusMeasure hs ht hst hφ hloc⟩

/-- *The slope fibres of $`\mathcal{G}_{\mathrm{inv}}` are nonempty.* For every $`(s, t)` in the
closed slope triangle there is a translation-invariant lozenge Gibbs probability measure of slope
$`(s, t)`: a weak limit point of the torus measures $`\mu^{s,t}_n`, which exists because the space
of probability measures on {lean}`TriEdge → Bool` is weakly compact. -/
theorem exists_mem_lozengeGibbsInvariant_lozengeSlope_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ 1) :
    ∃ ν : ProbabilityMeasure (TriEdge → Bool),
      (ν : Measure (TriEdge → Bool)) ∈ lozengeGibbsInvariant ∧
        lozengeSlope (ν : Measure (TriEdge → Bool)) = (s, t) := by
  let μ : ℕ → ProbabilityMeasure (TriEdge → Bool) := fun n =>
    ⟨torusMeasure (max n 1) s t, isProbabilityMeasure_torusMeasure (by omega) hs ht hst⟩
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace (map μ atTop)
  refine ⟨ν,
    mem_lozengeGibbsInvariant_and_lozengeSlope_eq_of_mapClusterPt_torusMeasure hs ht hst ?_ hν⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [μ, max_eq_left hn]

/-! ### Weighted torus limits -/

/-- *Torus Boltzmann limits are invariant lozenge Gibbs measures.* For positive type weights
{lean}`t`, torus sizes {lean}`n₁`, {lean}`n₂` tending to infinity along a non-trivial filter
{lean}`l`, and a measure {lean}`ν` to which the Boltzmann measures $`\mu^w_{n_1,n_2}` of the weight
$`w(e) = t(k(e))` converge locally around the origin, {lean}`ν` is a translation-invariant lozenge
Gibbs measure. -/
theorem mem_lozengeGibbsInvariant_of_localConvergence_torusBoltzmannMeasure {ι : Type*}
    {l : Filter ι} [l.NeBot] {n₁ n₂ : ι → ℕ} [∀ k, NeZero (n₁ k)] [∀ k, NeZero (n₂ k)]
    (hn₁ : Tendsto n₁ l atTop) (hn₂ : Tendsto n₂ l atTop) {t : Fin 3 → ℝ} (ht : ∀ j, 0 < t j)
    {ν : Measure (TriEdge → Bool)}
    (hν : LocalConvergence l (fun k => torusBoltzmannMeasure (n₁ k) (n₂ k) fun e => t e.k)
      (fun _ => 0) ν) :
    ν ∈ lozengeGibbsInvariant :=
  mem_lozengeGibbsInvariant_of_localConvergence_of_cylinder_eq hn₁ hn₂
    (.of_forall fun _ => isProbabilityMeasure_torusBoltzmannMeasure (fun e => (ht e.k).le)
      (torusPartitionFunction_pos (NeZero.pos _) (NeZero.pos _) fun e => ht e.k))
    (fun _ => torusBoltzmannMeasure_setOf_not_isTiling _)
    (fun _ => torusBoltzmannMeasure_cylinder_eq t) hν

/-- *Weak limit points of torus Boltzmann measures are invariant lozenge Gibbs measures.* For type
weights {lean}`t` and torus sizes {lean}`n₁`, {lean}`n₂` tending to infinity along a filter
{lean}`l`, let $`\mu_k` be probability measures equal to the Boltzmann measures
$`\mu^w_{n_1 k, n_2 k}` of the weight $`w(e) = t(k(e))` eventually along {lean}`l`, as they are for
positive {lean}`t`. Every weak limit point {lean}`ν` of {lean}`μ` along {lean}`l` is a
translation-invariant lozenge Gibbs measure. -/
theorem mem_lozengeGibbsInvariant_of_mapClusterPt_torusBoltzmannMeasure {ι : Type*}
    {l : Filter ι} {n₁ n₂ : ι → ℕ} [∀ k, NeZero (n₁ k)] [∀ k, NeZero (n₂ k)]
    (hn₁ : Tendsto n₁ l atTop) (hn₂ : Tendsto n₂ l atTop) {t : Fin 3 → ℝ}
    {μ : ι → ProbabilityMeasure (TriEdge → Bool)}
    (hμ : ∀ᶠ k in l, (μ k : Measure (TriEdge → Bool)) =
      torusBoltzmannMeasure (n₁ k) (n₂ k) fun e => t e.k)
    {ν : ProbabilityMeasure (TriEdge → Bool)} (hν : MapClusterPt ν l μ) :
    (ν : Measure (TriEdge → Bool)) ∈ lozengeGibbsInvariant := by
  obtain ⟨U, hU, hloc⟩ := exists_ultrafilter_localConvergence_of_mapClusterPt hμ hν
  refine mem_lozengeGibbsInvariant_of_localConvergence_of_cylinder_eq (hn₁.mono_left hU)
    (hn₂.mono_left hU) ((hμ.filter_mono hU).mono fun k hk => by
      rw [← hk]
      infer_instance)
    (fun _ => torusBoltzmannMeasure_setOf_not_isTiling _)
    (fun _ => torusBoltzmannMeasure_cylinder_eq t) hloc

end TauCeti
