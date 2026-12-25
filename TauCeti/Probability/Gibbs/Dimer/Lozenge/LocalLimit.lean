/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Combinatorics.Tiling.Lozenge.PartitionFunction
import TauCeti.Combinatorics.Tiling.Lozenge.Region.Window
import TauCeti.MeasureTheory.Constructions.Cylinder.FullShift
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Basic
import TauCeti.Probability.UniformSampling
import scripts.DocRoles

set_option doc.verso true

/-!
# Local convergence and local limits of uniform measures on tilings

For measures $`\mu_k` on configurations
{forward_lean (ns := TauCeti.LocalConvergence)}`TriEdge → Bool` and vertices $`v_k`, indexed along a
filter $`l`, the local statistics of $`\mu_k` around $`v_k` converge to a measure $`\nu`
({forward_lean}`TauCeti.LocalConvergence l μ v ν`) when for every finite window $`E` and every
pattern $`\sigma`, the mass under $`\mu_k` of the configurations with the pattern $`\sigma` on the
translated window $`v_k +_{\mathrm{v}} E`,
$`\mu_k(\{\omega \mid \forall e \in E,\ \omega(v_k +_{\mathrm{v}} e) = \sigma(e)\})`, tends to
$`\nu(\{\omega \mid \forall e \in E,\ \omega(e) = \sigma(e)\})`. This is the cylinder form of the
weak convergence of the translated measures $`\tau_{-v_k \cdot} \mu_k`
({forward}`TauCeti.localConvergence_iff_map`), Aggarwal's convergence in distribution of the local
statistics.

Local limits of finite measures are unique ({forward}`TauCeti.LocalConvergence.unique`), local
limits of probability measures are probability measures
({forward}`TauCeti.LocalConvergence.isProbabilityMeasure`), a constant family converges to itself
around the origin ({forward}`MeasureTheory.Measure.localConvergence_const`), shifting every vertex
$`v_k` by $`w` shifts the limit ({forward}`TauCeti.LocalConvergence.add_const`), and local limits
pass to reindexings such as subsequences ({forward}`TauCeti.LocalConvergence.comp`). Since cylinders
are clopen and the space of probability measures on
{forward_lean (ns := TauCeti.LocalConvergence)}`TriEdge → Bool` is weakly compact, local convergence
of probability measures is the weak convergence of the translated measures
({forward}`TauCeti.localConvergence_iff_tendsto`), in particular weak convergence itself around the
origin ({forward}`TauCeti.localConvergence_zero_iff_tendsto`). It is enough that the masses of the
configurations containing every edge of a translated window converge, the criterion by correlation
functions ({forward}`TauCeti.localConvergence_iff_forall_tendsto_true`). Local limits always exist
along an ultrafilter finer than $`l`, the filter form of a subsequence
({forward}`TauCeti.exists_localConvergence`), and along a subsequence of a sequence
({forward}`TauCeti.exists_strictMono_localConvergence`).

If the $`\mu_k` are carried by the tilings of regions $`R_k` and every face eventually lies in
$`R_k - v_k`, every local limit is carried by plane tilings
({forward}`TauCeti.LocalConvergence.measure_setOf_not_isTiling`): a face with other than exactly one
edge is eventually seen inside a face of $`R_k`, where the $`\mu_k` see exactly one. If moreover
each cylinder identity of lozenge Gibbs measures, on windows translated by $`v_k`, holds for the
$`\mu_k` from some point on, every local limit is lozenge Gibbs
({forward}`TauCeti.LocalConvergence.isLozengeGibbs`). Around the origin this covers limits of
lozenge Gibbs measures ({forward}`TauCeti.isLozengeGibbs_of_localConvergence`) and of the uniform
measures on the tilings of growing tori
({forward}`TauCeti.isLozengeGibbs_of_localConvergence_of_eventually`); translation invariance passes
to such limits too ({forward}`TauCeti.vaddInvariantMeasure_of_localConvergence`). If the $`R_k` are
finite and tileable and $`\mu_k` is the uniform measure on the tilings of $`R_k`, every local limit
is a lozenge Gibbs measure ({forward}`TauCeti.localLimit_isLozengeGibbs`): the cylinder identities
hold for the uniform measure on the tilings of $`R_k` on every window translated by $`v_k`
({name}`TauCeti.uniformOn_setOf_isTiling_cylinder_eq`). The limit need not be translation invariant;
proving invariance, and identifying the limit, is the content of Aggarwal's universality theorem.

## Main definitions

* {forward_lean}`TauCeti.LocalConvergence l μ v ν`: the local statistics of $`\mu k` around $`v k`
  converge along $`l` to $`\nu`.

## Main statements

* {forward}`TauCeti.LocalConvergence.unique`: local limits of finite measures are unique.
* {forward}`TauCeti.LocalConvergence.add_const`: shifting the vertices shifts the limit.
* {forward}`TauCeti.LocalConvergence.comp`: local limits pass to reindexings, such as subsequences.
* {forward}`TauCeti.localConvergence_iff_tendsto`,
  {forward}`TauCeti.localConvergence_zero_iff_tendsto`: local convergence of probability measures is
  weak convergence of the translated measures.
* {forward}`TauCeti.localConvergence_iff_forall_tendsto_true`: the criterion by correlation
  functions.
* {forward}`TauCeti.localConvergence_zero_iff`: around the origin, local convergence is convergence
  of the cylinder masses.
* {forward}`TauCeti.exists_localConvergence`, {forward}`TauCeti.exists_strictMono_localConvergence`:
  local limits of probability measures exist along an ultrafilter finer than $`l`, and along a
  subsequence.
* {forward}`TauCeti.LocalConvergence.measure_setOf_not_isTiling`: local limits of measures carried
  by the tilings of exhausting regions are carried by plane tilings.
* {forward}`TauCeti.LocalConvergence.isLozengeGibbs`: local limits satisfying the cylinder
  identities eventually are lozenge Gibbs.
* {forward}`TauCeti.isLozengeGibbs_of_localConvergence`,
  {forward}`TauCeti.isLozengeGibbs_of_localConvergence_of_eventually`,
  {forward}`TauCeti.vaddInvariantMeasure_of_localConvergence`: the case of limits around the origin,
  and translation invariance of such limits.
* {forward}`TauCeti.localLimit_isLozengeGibbs`: local limits of the uniform measures on the tilings
  of finite tileable exhausting regions are lozenge Gibbs measures.

## References

* A. Aggarwal, _Universality for lozenge tiling local statistics_, Ann. of Math. 198 (2023),
  Section 1.2.
* V. Gorin, _Lectures on random lozenge tilings_, Cambridge Stud. Adv. Math. 193 (2021),
  Section 13.2.
* R. Kenyon, _Lectures on dimers_, IAS/Park City Math. Ser. 16 (2009), Section 5.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology SymbolicDynamics

namespace TauCeti

variable {ι : Type*} {l : Filter ι} {μ : ι → Measure (TriEdge → Bool)} {v : ι → ℤ × ℤ}
  {ν : Measure (TriEdge → Bool)}

/-- *Local convergence.* The local statistics of $`\mu k` around the vertices $`v k` converge along
{lean}`l` to {lean}`ν`: for every finite window $`E` and every pattern $`\sigma`, the mass under
$`\mu k` of the configurations with the pattern $`\sigma` on the translated window
$`v k +_{\mathrm{v}} E` tends to the mass under {lean}`ν` of the configurations with the pattern
$`\sigma` on $`E`. -/
def LocalConvergence (l : Filter ι) (μ : ι → Measure (TriEdge → Bool)) (v : ι → ℤ × ℤ)
    (ν : Measure (TriEdge → Bool)) : Prop :=
  ∀ (E : Finset TriEdge) (σ : TriEdge → Bool),
    Tendsto (fun k => μ k {ω | ∀ e ∈ E, ω (v k +ᵥ e) = σ e}) l (𝓝 (ν {ω | ∀ e ∈ E, ω e = σ e}))

theorem localConvergence_iff :
    LocalConvergence l μ v ν ↔ ∀ (E : Finset TriEdge) (σ : TriEdge → Bool),
      Tendsto (fun k => μ k {ω | ∀ e ∈ E, ω (v k +ᵥ e) = σ e}) l
        (𝓝 (ν {ω | ∀ e ∈ E, ω e = σ e})) :=
  Iff.rfl

/-- *Around the origin, local convergence is convergence of the cylinder masses.* -/
theorem localConvergence_zero_iff :
    LocalConvergence l μ (fun _ => 0) ν ↔ ∀ (E : Finset TriEdge) (σ : TriEdge → Bool),
      Tendsto (fun k => μ k {ω | ∀ e ∈ E, ω e = σ e}) l (𝓝 (ν {ω | ∀ e ∈ E, ω e = σ e})) := by
  simp only [localConvergence_iff, zero_vadd]

/-- The mass of a cylinder under the translate $`\tau_{-w \cdot} \mu` of a measure is the mass under
{lean}`μ` of the translated cylinder. -/
theorem _root_.MeasureTheory.Measure.map_neg_vadd_setOf_forall_mem_eq
    (μ : Measure (TriEdge → Bool)) (w : ℤ × ℤ) (E : Finset TriEdge) (σ : TriEdge → Bool) :
    μ.map (-w +ᵥ ·) {ω | ∀ e ∈ E, ω e = σ e} = μ {ω | ∀ e ∈ E, ω (w +ᵥ e) = σ e} := by
  have hC : MeasurableSet {ω : TriEdge → Bool | ∀ e ∈ E, ω e = σ e} :=
    FullShift.measurableSet_cylinder E σ
  rw [Measure.map_apply (measurable_const_vadd _) hC]
  congr 1
  ext ω
  simp

/-- *Local convergence is convergence of the cylinder masses of the translated measures*
$`\tau_{-v k \cdot} \mu k`. -/
theorem localConvergence_iff_map :
    LocalConvergence l μ v ν ↔ ∀ (E : Finset TriEdge) (σ : TriEdge → Bool),
      Tendsto (fun k => (μ k).map (-v k +ᵥ ·) {ω | ∀ e ∈ E, ω e = σ e}) l
        (𝓝 (ν {ω | ∀ e ∈ E, ω e = σ e})) := by
  simp only [Measure.map_neg_vadd_setOf_forall_mem_eq, localConvergence_iff]

/-- *Local limits are unique*: two finite local limits of the same measures around the same
vertices along a non-trivial filter are equal. -/
theorem LocalConvergence.unique [l.NeBot] {ν' : Measure (TriEdge → Bool)} [IsFiniteMeasure ν]
    (h : LocalConvergence l μ v ν) (h' : LocalConvergence l μ v ν') : ν = ν' :=
  FullShift.measure_ext_of_cylinder fun E σ => tendsto_nhds_unique (h E σ) (h' E σ)

/-- *Local limits of probability measures are probability measures.* -/
theorem LocalConvergence.isProbabilityMeasure [l.NeBot] (h : LocalConvergence l μ v ν)
    (hμ : ∀ᶠ k in l, IsProbabilityMeasure (μ k)) : IsProbabilityMeasure ν := by
  have h₁ := h ∅ fun _ => true
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ofPred_true] at h₁
  exact ⟨tendsto_nhds_unique h₁ <| tendsto_const_nhds.congr' <|
    hμ.mono fun k hk => hk.measure_univ.symm⟩

/-- A constant family of measures converges locally to itself around the origin. -/
theorem _root_.MeasureTheory.Measure.localConvergence_const (μ : Measure (TriEdge → Bool)) :
    LocalConvergence l (fun _ => μ) (fun _ => 0) μ := fun E σ => by
  simp only [zero_vadd]
  exact tendsto_const_nhds

/-- *Shifting the vertices shifts the limit*: if the local statistics of $`\mu k` around $`v k`
converge to {lean}`ν`, then those around $`v k + w` converge to the translate
$`\tau_{-w \cdot} \nu`, the local statistics of {lean}`ν` around {lean}`w`. -/
theorem LocalConvergence.add_const (h : LocalConvergence l μ v ν) (w : ℤ × ℤ) :
    LocalConvergence l μ (fun k => v k + w) (ν.map (-w +ᵥ ·)) := fun E σ => by
  classical
  have hE := h (E.image (w +ᵥ ·)) fun e => σ (-w +ᵥ e)
  simp only [Finset.forall_mem_image, neg_vadd_vadd] at hE
  simpa only [Measure.map_neg_vadd_setOf_forall_mem_eq, add_vadd] using hE

/-- Local convergence along a filter implies local convergence along every finer filter. -/
theorem LocalConvergence.mono_left {l' : Filter ι} (h : LocalConvergence l μ v ν) (hl : l' ≤ l) :
    LocalConvergence l' μ v ν := fun E σ =>
  (h E σ).mono_left hl

/-- *Local limits pass to reindexings*: if the local statistics of $`\mu k` around $`v k` converge
along {lean}`l` to {lean}`ν` and {lean}`φ` tends to {lean}`l` along {lean}`l'`, then those of
$`\mu(\varphi(j))` around $`v(\varphi(j))` converge along {lean}`l'` to {lean}`ν`. For instance,
local limits of sequences pass to subsequences. -/
theorem LocalConvergence.comp {κ : Type*} {l' : Filter κ} {φ : κ → ι}
    (h : LocalConvergence l μ v ν) (hφ : Tendsto φ l' l) :
    LocalConvergence l' (μ ∘ φ) (v ∘ φ) ν := fun E σ =>
  (h E σ).comp hφ

/-- Weak convergence of the translated measures $`\tau_{-v k \cdot} \mu k` to {lean}`ν` gives local
convergence to {lean}`ν`, since cylinders are clopen. -/
private theorem localConvergence_of_tendsto_map {μ : ι → ProbabilityMeasure (TriEdge → Bool)}
    {ν : ProbabilityMeasure (TriEdge → Bool)}
    (h : Tendsto (fun k => (μ k).map (-v k +ᵥ ·)) l (𝓝 ν)) :
    LocalConvergence l (fun k => μ k) v ν :=
  localConvergence_iff_map.2 fun E σ =>
    ((ProbabilityMeasure.continuous_measure_of_isClopen
      ⟨FullShift.isClosed_cylinder E σ, FullShift.isOpen_cylinder E σ⟩).tendsto _).comp h

/-- If every local limit of probability measures $`\mu k` around $`v k` along an ultrafilter finer
than {lean}`l` is {lean}`ν`, then the translated measures $`\tau_{-v k \cdot} \mu k` converge weakly
to {lean}`ν`: the space of probability measures is weakly compact, and every weak cluster point of
the translated measures is such a local limit. -/
private theorem tendsto_map_of_forall_ultrafilter {μ : ι → ProbabilityMeasure (TriEdge → Bool)}
    {ν : ProbabilityMeasure (TriEdge → Bool)}
    (h : ∀ (U : Ultrafilter ι) (ν' : ProbabilityMeasure (TriEdge → Bool)), ↑U ≤ l →
      LocalConvergence (U : Filter ι) (fun k => μ k) v ν' → ν' = ν) :
    Tendsto (fun k => (μ k).map (-v k +ᵥ ·)) l (𝓝 ν) :=
  tendsto_nhds_of_unique_mapClusterPt fun ν' hν' => by
    obtain ⟨U, hU, hT⟩ := mapClusterPt_iff_ultrafilter.1 hν'
    exact h U ν' hU (localConvergence_of_tendsto_map hT)

/-- *Local convergence is weak convergence of the translated measures.* For probability measures
$`\mu k` and {lean}`ν`, the local statistics of $`\mu k` around $`v k` converge to {lean}`ν` exactly
when the translated measures $`\tau_{-v k \cdot} \mu k` converge weakly to {lean}`ν`. -/
theorem localConvergence_iff_tendsto {μ : ι → ProbabilityMeasure (TriEdge → Bool)}
    {ν : ProbabilityMeasure (TriEdge → Bool)} :
    LocalConvergence l (fun k => μ k) v ν ↔
      Tendsto (fun k => (μ k).map (-v k +ᵥ ·)) l (𝓝 ν) :=
  ⟨fun h => tendsto_map_of_forall_ultrafilter fun _ _ hU hU' =>
    ProbabilityMeasure.toMeasure_injective (hU'.unique (h.mono_left hU)),
    localConvergence_of_tendsto_map⟩

/-- *The criterion by correlation functions.* For probability measures $`\mu k` and {lean}`ν`, the
local statistics of $`\mu k` around $`v k` converge to {lean}`ν` exactly when, for every finite
window $`F`, the mass under $`\mu k` of the configurations containing every edge of
$`v k +_{\mathrm{v}} F` tends to the mass under {lean}`ν` of the configurations containing every
edge of $`F`. -/
theorem localConvergence_iff_forall_tendsto_true {μ : ι → ProbabilityMeasure (TriEdge → Bool)}
    {ν : ProbabilityMeasure (TriEdge → Bool)} :
    LocalConvergence l (fun k => μ k) v ν ↔ ∀ F : Finset TriEdge,
      Tendsto (fun k => (μ k : Measure (TriEdge → Bool)) {ω | ∀ e ∈ F, ω (v k +ᵥ e) = true}) l
        (𝓝 ((ν : Measure (TriEdge → Bool)) {ω | ∀ e ∈ F, ω e = true})) := by
  refine ⟨fun h F => h F fun _ => true, fun h => localConvergence_iff_tendsto.2 <|
    tendsto_map_of_forall_ultrafilter fun _ _ hU hU' => ?_⟩
  -- A local limit along an ultrafilter finer than `l` has the correlation functions of `ν`.
  exact ProbabilityMeasure.toMeasure_injective <| measure_ext_of_cylinder_true fun F =>
    tendsto_nhds_unique (hU' F fun _ => true) ((h F).mono_left hU)

/-- *Around the origin, local convergence is weak convergence.* For probability measures, the local
statistics around the origin converge to {lean}`ν` exactly when the measures converge weakly to
{lean}`ν`. -/
theorem localConvergence_zero_iff_tendsto {μ : ι → ProbabilityMeasure (TriEdge → Bool)}
    {ν : ProbabilityMeasure (TriEdge → Bool)} :
    LocalConvergence l (fun k => μ k) (fun _ => 0) ν ↔ Tendsto μ l (𝓝 ν) := by
  rw [localConvergence_iff_tendsto]
  refine tendsto_congr fun k => ProbabilityMeasure.toMeasure_injective ?_
  simp

/-- *Local limits exist*: for probability measures $`\mu k` and vertices $`v k` along a non-trivial
filter {lean}`l`, there are an ultrafilter finer than {lean}`l`, the filter form of a subsequence,
and a probability measure $`\nu` such that the local statistics of $`\mu k` around $`v k` converge
to $`\nu` along the ultrafilter. -/
theorem exists_localConvergence [l.NeBot] (μ : ι → ProbabilityMeasure (TriEdge → Bool))
    (v : ι → ℤ × ℤ) :
    ∃ (U : Ultrafilter ι) (ν : ProbabilityMeasure (TriEdge → Bool)),
      ↑U ≤ l ∧ LocalConvergence (U : Filter ι) (fun k => μ k) v ν := by
  -- The translated measures have a weak cluster point, by weak compactness.
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace
    (map (fun k => (μ k).map (-v k +ᵥ ·)) l)
  obtain ⟨U, hU, hT⟩ := mapClusterPt_iff_ultrafilter.1 hν
  exact ⟨U, ν, hU, localConvergence_iff_tendsto.2 hT⟩

/-- *Local limits exist along subsequences*: for probability measures $`\mu n` and vertices $`v n`
indexed by $`\mathbb{N}`, there are a strictly increasing $`\varphi : \mathbb{N} \to \mathbb{N}` and
a probability measure $`\nu` such that the local statistics of $`\mu(\varphi(n))` around
$`v(\varphi(n))` converge to $`\nu`. -/
theorem exists_strictMono_localConvergence (μ : ℕ → ProbabilityMeasure (TriEdge → Bool))
    (v : ℕ → ℤ × ℤ) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure (TriEdge → Bool)), StrictMono φ ∧
      LocalConvergence atTop (fun n => μ (φ n)) (fun n => v (φ n)) ν := by
  -- The space of probability measures is weakly sequentially compact.
  obtain ⟨ν, φ, hφ, hT⟩ := SeqCompactSpace.tendsto_subseq fun n => (μ n).map (-v n +ᵥ ·)
  exact ⟨φ, ν, hφ, localConvergence_iff_tendsto.2 hT⟩

/-- *Local limits of measures on tilings of exhausting regions are carried by plane tilings.* If the
measures $`\mu k` are eventually carried by the tilings of regions $`R k`, every face $`f` satisfies
$`v k +_{\mathrm{v}} f \in R k` eventually, and the local statistics of $`\mu k` around $`v k`
converge to {lean}`ν`, then the configurations that are not plane tilings are {lean}`ν`-null. -/
theorem LocalConvergence.measure_setOf_not_isTiling [l.NeBot] {R : ι → Set TriFace}
    (h : LocalConvergence l μ v ν)
    (hμ : ∀ᶠ k in l, μ k {ω | ¬IsTiling (R k) {e | ω e = true}} = 0)
    (hv : ∀ f : TriFace, ∀ᶠ k in l, v k +ᵥ f ∈ R k) :
    ν {ω | ¬IsTiling univ {e | ω e = true}} = 0 := by
  refine measure_mono_null setOf_not_isTiling_subset ?_
  refine measure_iUnion_null fun f => measure_iUnion_null fun p =>
    measure_iUnion_null fun hp => ?_
  refine tendsto_nhds_unique (h f.edges fun e => p e.k) <| tendsto_const_nhds.congr' <|
    (hμ.and (hv f)).mono fun k ⟨hk, hf⟩ => (measure_mono_null ?_ hk).symm
  -- A tiling of `R k` meets the face `v k +ᵥ f` of `R k` in exactly one edge.
  intro ω hω hωt
  apply hp
  have hval : ∀ j, ω (v k +ᵥ f.edge j) = p j := fun j => by
    simpa using hω _ (f.edge_mem_edges j)
  simpa [hval] using (TriFace.existsUnique_mem_edges_iff _ _).1 (hωt.existsUnique hf)

/-! ### Local limits are lozenge Gibbs -/

/-- *Local limits satisfying the cylinder identities eventually are lozenge Gibbs.* Let the measures
$`\mu k` be eventually probability measures carried by the tilings of regions $`R k`, let every face
$`f` satisfy $`v k +_{\mathrm{v}} f \in R k` eventually, and let each cylinder identity of lozenge
Gibbs measures, on windows translated by $`v k`, hold for the $`\mu k` from some point on, depending
on the identity. If the local statistics of $`\mu k` around $`v k` converge to {lean}`ν` along a
non-trivial filter, then {lean}`ν` is lozenge Gibbs. -/
theorem LocalConvergence.isLozengeGibbs [l.NeBot] {R : ι → Set TriFace}
    (h : LocalConvergence l μ v ν) (hprob : ∀ᶠ k in l, IsProbabilityMeasure (μ k))
    (hμ : ∀ᶠ k in l, μ k {ω | ¬IsTiling (R k) {e | ω e = true}} = 0)
    (hv : ∀ f : TriFace, ∀ᶠ k in l, v k +ᵥ f ∈ R k)
    (hcyl : ∀ (F E : Finset TriEdge) (ω ω' : TriEdge → Bool),
      IsTiling univ {e | ω e = true} → IsTiling univ {e | ω' e = true} →
      (∀ e ∉ F, ω e = ω' e) →
      (∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) →
      ∀ᶠ k in l, μ k {η | ∀ e ∈ E, η (v k +ᵥ e) = ω e} =
        μ k {η | ∀ e ∈ E, η (v k +ᵥ e) = ω' e}) :
    IsLozengeGibbs ν :=
  isLozengeGibbs_iff.2 ⟨h.isProbabilityMeasure hprob, h.measure_setOf_not_isTiling hμ hv,
    fun F E ω ω' hω hω' hF hE => tendsto_nhds_unique (h E ω) <| (h E ω').congr' <|
      (hcyl F E ω ω' hω hω' hF hE).mono fun _ hk => hk.symm⟩

/-- *Limits of cylinder probabilities satisfying the cylinder identities eventually are lozenge
Gibbs*: if, along a non-trivial filter, the measures $`\mu k` are eventually probability measures
carried by plane tilings, each cylinder identity of lozenge Gibbs measures eventually holds for
them, and the local statistics of $`\mu k` around the origin converge to {lean}`ν`, then {lean}`ν`
is lozenge Gibbs. Unlike {forward}`TauCeti.isLozengeGibbs_of_localConvergence`, the $`\mu k` need
not be lozenge Gibbs: each cylinder identity is only required from some point on, depending on the
identity, as for the uniform measures on the tilings of growing tori. -/
theorem isLozengeGibbs_of_localConvergence_of_eventually [l.NeBot]
    (hprob : ∀ᶠ k in l, IsProbabilityMeasure (μ k))
    (htil : ∀ᶠ k in l, μ k {ω | ¬IsTiling univ {e | ω e = true}} = 0)
    (hcyl : ∀ (F E : Finset TriEdge) (ω ω' : TriEdge → Bool),
      IsTiling univ {e | ω e = true} → IsTiling univ {e | ω' e = true} →
      (∀ e ∉ F, ω e = ω' e) →
      (∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) →
      ∀ᶠ k in l, μ k {η | ∀ e ∈ E, η e = ω e} = μ k {η | ∀ e ∈ E, η e = ω' e})
    (hν : LocalConvergence l μ (fun _ => 0) ν) :
    IsLozengeGibbs ν :=
  hν.isLozengeGibbs (R := fun _ => univ) hprob htil (fun _ => .of_forall fun _ => mem_univ _)
    (by simpa only [zero_vadd] using hcyl)

/-- *Lozenge Gibbs measures are preserved by limits of cylinder probabilities*: if, along a
non-trivial filter, the measures $`\mu k` are eventually lozenge Gibbs and their local statistics
around the origin converge to {lean}`ν`, then {lean}`ν` is lozenge Gibbs. -/
theorem isLozengeGibbs_of_localConvergence [l.NeBot] (hμ : ∀ᶠ k in l, IsLozengeGibbs (μ k))
    (hν : LocalConvergence l μ (fun _ => 0) ν) :
    IsLozengeGibbs ν :=
  isLozengeGibbs_of_localConvergence_of_eventually (hμ.mono fun _ hk => hk.isProbabilityMeasure)
    (hμ.mono fun _ hk => hk.measure_setOf_not_isTiling)
    (fun _ _ _ _ hω hω' hF hE => hμ.mono fun _ hk => hk.cylinder hω hω' hF hE) hν

/-- *Translation invariance is preserved by limits of cylinder probabilities*: if, along a
non-trivial filter, the local statistics around the origin of translation-invariant measures
$`\mu k` converge to a finite measure {lean}`ν`, then {lean}`ν` is translation invariant. -/
theorem vaddInvariantMeasure_of_localConvergence [l.NeBot]
    [∀ k, VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (μ k)] [IsFiniteMeasure ν]
    (hν : LocalConvergence l μ (fun _ => 0) ν) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) ν := by
  classical
  rw [localConvergence_zero_iff] at hν
  refine ⟨fun w A hA => ?_⟩
  have hmap : ν.map (w +ᵥ ·) = ν := by
    refine FullShift.measure_ext_of_cylinder fun E ω => ?_
    -- The preimage of a cylinder under a translation is the cylinder of the translated pattern
    -- on the translated window.
    have hpre : (w +ᵥ ·) ⁻¹' FullShift.cylinder E ω =
        {η | ∀ e ∈ E.image (-w +ᵥ ·), η e = ω (w +ᵥ e)} := by
      ext η
      simp [FullShift.mem_cylinder]
    have hcyl : ∀ k, μ k {η | ∀ e ∈ E.image (-w +ᵥ ·), η e = ω (w +ᵥ e)} =
        μ k {η | ∀ e ∈ E, η e = ω e} := fun k => by
      rw [← hpre]
      exact VAddInvariantMeasure.measure_preimage_vadd _ (FullShift.measurableSet_cylinder E ω)
    rw [Measure.map_apply (measurable_const_vadd w) (FullShift.measurableSet_cylinder E ω), hpre]
    exact tendsto_nhds_unique ((hν _ _).congr hcyl) (hν E ω)
  rw [← Measure.map_apply (measurable_const_vadd w) hA, hmap]

/-- *Local limits of uniform measures on tilings are Gibbs.* Let $`R k` be finite regions,
eventually tileable, and $`v k` vertices such that every face $`f` satisfies
$`v k +_{\mathrm{v}} f \in R k` eventually. If the local statistics around $`v k` of the uniform
measures on the tilings of $`R k` converge to {lean}`ν` along a non-trivial filter, then {lean}`ν`
is a lozenge Gibbs measure. -/
theorem localLimit_isLozengeGibbs [l.NeBot] {R : ι → Finset TriFace}
    (hR : ∀ᶠ k in l, ∃ M, IsTiling (R k : Set TriFace) M)
    (hv : ∀ f : TriFace, ∀ᶠ k in l, v k +ᵥ f ∈ R k)
    (hν : LocalConvergence l
      (fun k => uniformOn {ω : TriEdge → Bool | IsTiling (R k : Set TriFace) {e | ω e = true}})
      v ν) :
    IsLozengeGibbs ν := by
  classical
  refine hν.isLozengeGibbs (R := fun k => (R k : Set TriFace)) ?_
    (.of_forall fun _ => Probability.uniformOn_compl_self _) hv
    fun F E ω ω' hω hω' hF hE => ?_
  · -- A tileable finite region has finitely many tilings, and at least one.
    refine hR.mono fun k ⟨M, hM⟩ => isProbabilityMeasure_uniformOn
      (finite_setOf_isTiling_setOf_eq_true (R k)) ⟨fun e => decide (e ∈ M), ?_⟩
    rwa [mem_ofPred_eq, setOf_decide_mem_eq]
  · -- The plane tilings `ω`, `ω'` agree off `E`, so the cylinder identity holds for every `k`.
    exact .of_forall fun k => uniformOn_setOf_isTiling_cylinder_eq hω hω' fun e he =>
      hF e fun heF => he (subset_of_forall_mem_edges_imp_mem hE heF)

end TauCeti
