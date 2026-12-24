/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Broken
public import TauCeti.Topology.PathSpace.Moore.Sampling
import TauCeti.Topology.Algebra.Monoid
import scripts.DocRoles

set_option doc.verso true

/-!
# Sliding the sampled vertices along a broken geodesic

Abouzaid's finite-dimensional approximation of the free loop space of a Riemannian manifold $`M`
uses the distance cuts $`\mathcal{L}^nM = \{q \in M^{n+1} \mid d(q_i, q_{i-1}) \le \delta_i\}`, the
maps $`\operatorname{geo}^n : \mathcal{L}^nM \to \mathcal{L}M` to the closed broken geodesics
through their vertices ({name}`TauCeti.Manifold.cyclicDistanceCutBrokenGeodesic`), the embeddings
$`\iota^n : \mathcal{L}^nM \to \mathcal{L}^{n+1}M` repeating the first vertex
({name}`TauCeti.cyclicDistanceCutRepeatFirst`), and the sampling maps
$`\operatorname{ev}_{m+1} : \mathcal{L}M \to M^{m+1}` at $`m + 1` equally spaced times
({name}`TauCeti.MoorePath.sample`). This file proves that sampling a broken geodesic finely enough
gives back its vertices up to homotopy: for $`m = n + k`, the composite
$`\operatorname{ev}_{m+1} \circ \operatorname{geo}^n` lands in a distance cut $`\mathcal{L}^mM` and
is homotopic inside it to the iterate $`\iota^{m-1} \circ \cdots \circ \iota^n` repeating the first
vertex $`k` more times ({forward}`TauCeti.Manifold.cyclicDistanceCutSampleBrokenGeodesicHomotopy`).
This is the step of the proof that the colimit of the approximations is weakly equivalent to the
free loop space which shows injectivity on homotopy groups: a sphere in $`\mathcal{L}^nM` whose
broken geodesics bound in $`\mathcal{L}M` already bounds in some $`\mathcal{L}^mM`.

The homotopy slides the sampled vertices along the broken geodesic. The closed broken geodesic
through $`q` is $`1`-Lipschitz in its time
({name}`TauCeti.Manifold.lipschitzWith_brokenGeodesicLoop`), and it passes through the vertex $`q_i`
at the time $`d(q_0, q_1) + \cdots + d(q_{i-1}, q_i)`
({name}`TauCeti.Manifold.brokenGeodesicLoop_apply_partialSum`). Evaluated at these vertex times,
with the first one repeated, it gives the iterate of $`\iota`; evaluated at the equally spaced times
it gives the samples. Along the linear interpolation between the two families of times, the
consecutive times stay ordered and their gaps stay below the cut-offs: the gaps between vertex times
are the edges of $`q`, and the gaps between equally spaced times are the length divided by $`m + 1`
({name}`TauCeti.combo_mem_cyclicDistanceCutTimes`). Since the broken geodesic is $`1`-Lipschitz, the
interpolated samples lie in the distance cut all along.

## Main definitions

* {forward}`TauCeti.Manifold.slideTimes`: the times at which the slide samples the broken geodesic.
* {forward}`TauCeti.Manifold.cyclicDistanceCutSampleBrokenGeodesic`: the composite
  $`\operatorname{ev}_{m+1} \circ \operatorname{geo}^n` of distance cuts.
* {forward}`TauCeti.Manifold.cyclicDistanceCutSampleBrokenGeodesicHomotopy`: the homotopy from the
  iterate of $`\iota` to $`\operatorname{ev}_{m+1} \circ \operatorname{geo}^n`.

## Main results

* {forward}`TauCeti.Manifold.sample_cyclicDistanceCutBrokenGeodesic_mem_cyclicDistanceCut`: the
  equally spaced samples of a broken geodesic through a tuple of a distance cut lie in a distance
  cut.
* {forward}`TauCeti.Manifold.coe_cyclicDistanceCutSampleBrokenGeodesicHomotopy_apply_zero`: the
  slide keeps the first vertex.
* {forward}`TauCeti.Manifold.homotopic_cyclicDistanceCutRepeatFirstIterate_sampleBrokenGeodesic`:
  $`\iota^{m-1} \circ \cdots \circ \iota^n \simeq \operatorname{ev}_{m+1} \circ \operatorname{geo}^n`
  as maps $`\mathcal{L}^nM \to \mathcal{L}^mM`.

## References

* M. Abouzaid, _Symplectic cohomology and Viterbo's theorem_, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2, Proposition 11.2.4.
* J. Milnor, _Morse theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

open Bundle Manifold Metric Set
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))

/-! ### Sliding the samples inside a distance cut -/

section Cut

include hr

/-- The $`m + 1` equally spaced samples of the closed broken geodesic through a tuple of the
distance cut with cut-offs {lean}`δ` lie in the distance cut with cut-offs {lean}`δ'` when
$`\sum_i \delta(i) \le (m + 1) \cdot \delta'(j)` for every $`j`: the broken geodesic is
$`1`-Lipschitz and its length is at most {lean}`∑ i, δ i`. -/
theorem sample_cyclicDistanceCutBrokenGeodesic_mem_cyclicDistanceCut {n : ℕ}
    {δ : Fin (n + 1) → ℝ} (hδ : ∀ i, δ i < r) {m : ℕ} {δ' : Fin (m + 1) → ℝ}
    (hm : ∀ j, ∑ i, δ i ≤ ((m + 1 : ℕ) : ℝ) * δ' j) (q : cyclicDistanceCut (X := M) δ) :
    (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.sample (m + 1) ∈
      cyclicDistanceCut δ' := by
  have hL := length_cyclicDistanceCutBrokenGeodesic_le hr hδ q
  rw [funext (MoorePath.sample_apply _ (m + 1)), MooreFreeLoopSpace.length_toMoorePath]
  rw [cyclicDistanceCutBrokenGeodesic_apply] at hL ⊢
  exact MooreFreeLoopSpace.apply_mem_cyclicDistanceCut (lipschitzWith_brokenGeodesicLoop hr _ _ _)
    (mul_div_mem_cyclicDistanceCutTimes fun j ↦ hL.trans (hm j))

/-- *Sampling broken geodesics,
$`\operatorname{ev}_{m+1} \circ \operatorname{geo}^n : \mathcal{L}^nM \to \mathcal{L}^mM`.* For
cut-offs $`\delta i < r`, the $`m + 1` equally spaced samples ({name}`TauCeti.MoorePath.sample`) of
the closed broken geodesic through each tuple of the distance cut with cut-offs {lean}`δ`, as a
continuous map to the distance cut with cut-offs {lean}`δ'`, when
$`\sum_i \delta(i) \le (m + 1) \cdot \delta'(j)` for every $`j`. -/
def cyclicDistanceCutSampleBrokenGeodesic {n : ℕ} {δ : Fin (n + 1) → ℝ} (hδ : ∀ i, δ i < r)
    (m : ℕ) {δ' : Fin (m + 1) → ℝ} (hm : ∀ j, ∑ i, δ i ≤ ((m + 1 : ℕ) : ℝ) * δ' j) :
    C(cyclicDistanceCut (X := M) δ, cyclicDistanceCut (X := M) δ') where
  toFun q := ⟨(cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.sample (m + 1),
    sample_cyclicDistanceCutBrokenGeodesic_mem_cyclicDistanceCut hr hδ hm q⟩
  continuous_toFun := ((MoorePath.continuous_sample _).comp
    (MooreFreeLoopSpace.continuous_toMoorePath.comp (map_continuous _))).subtype_mk _

@[simp]
theorem coe_cyclicDistanceCutSampleBrokenGeodesic_apply {n : ℕ} {δ : Fin (n + 1) → ℝ}
    (hδ : ∀ i, δ i < r) (m : ℕ) {δ' : Fin (m + 1) → ℝ}
    (hm : ∀ j, ∑ i, δ i ≤ ((m + 1 : ℕ) : ℝ) * δ' j) (q : cyclicDistanceCut (X := M) δ) :
    (cyclicDistanceCutSampleBrokenGeodesic hr hδ m hm q : Fin (m + 1) → M) =
      (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath.sample (m + 1) :=
  (rfl)

/-- The first sample of the broken geodesic through {lean}`q` is its base point, the first vertex
$`q_0`. -/
theorem coe_cyclicDistanceCutSampleBrokenGeodesic_apply_zero {n : ℕ} {δ : Fin (n + 1) → ℝ}
    (hδ : ∀ i, δ i < r) (m : ℕ) {δ' : Fin (m + 1) → ℝ}
    (hm : ∀ j, ∑ i, δ i ≤ ((m + 1 : ℕ) : ℝ) * δ' j) (q : cyclicDistanceCut (X := M) δ) :
    (cyclicDistanceCutSampleBrokenGeodesic hr hδ m hm q : Fin (m + 1) → M) 0 = q.val 0 := by
  simp

/-- The times of the slide at {lean}`s`: the convex combination $`(1 - s) a_j + s b_j` of the time
$`a_j` at which the closed broken geodesic through {lean}`q` passes through the {lean}`j`-th vertex
of $`(q_0, \ldots, q_0, q_1, \ldots, q_n)` and the equally spaced time $`b_j = L j / (n + k + 1)`
for its length $`L`. -/
def slideTimes {n k : ℕ} {δ : Fin (n + 1) → ℝ} (hδ : ∀ i, δ i < r) (s : unitInterval)
    (q : cyclicDistanceCut (X := M) δ) (j : Fin (n + k + 1)) : ℝ≥0 :=
  unitInterval.toNNReal (unitInterval.symm s) *
      Fin.partialSum (fun i ↦ nnDist (q.val i) (q.val (i + 1))) (Fin.castSucc ⟨j - k, by omega⟩) +
    unitInterval.toNNReal s * ((cyclicDistanceCutBrokenGeodesic hr hδ q).length *
      ((j : ℕ) / (n + k + 1 : ℕ) : ℝ≥0))

/-- The defining formula of the times of the slide. -/
theorem slideTimes_def {n k : ℕ} {δ : Fin (n + 1) → ℝ} (hδ : ∀ i, δ i < r) (s : unitInterval)
    (q : cyclicDistanceCut (X := M) δ) (j : Fin (n + k + 1)) :
    slideTimes hr hδ s q j = unitInterval.toNNReal (unitInterval.symm s) *
        Fin.partialSum (fun i ↦ nnDist (q.val i) (q.val (i + 1)))
          (Fin.castSucc ⟨j - k, by omega⟩) +
      unitInterval.toNNReal s * ((cyclicDistanceCutBrokenGeodesic hr hδ q).length *
        ((j : ℕ) / (n + k + 1 : ℕ) : ℝ≥0)) :=
  (rfl)

/-- At the start of the slide, the times are the vertex times. -/
@[simp]
theorem slideTimes_zero {n k : ℕ} {δ : Fin (n + 1) → ℝ} (hδ : ∀ i, δ i < r)
    (q : cyclicDistanceCut (X := M) δ) (j : Fin (n + k + 1)) :
    slideTimes hr hδ 0 q j =
      Fin.partialSum (fun i ↦ nnDist (q.val i) (q.val (i + 1)))
        (Fin.castSucc ⟨j - k, by omega⟩) := by
  simp [slideTimes]

/-- At the end of the slide, the times are the equally spaced times. -/
@[simp]
theorem slideTimes_one {n k : ℕ} {δ : Fin (n + 1) → ℝ} (hδ : ∀ i, δ i < r)
    (q : cyclicDistanceCut (X := M) δ) (j : Fin (n + k + 1)) :
    slideTimes hr hδ 1 q j =
      (cyclicDistanceCutBrokenGeodesic hr hδ q).length * ((j : ℕ) / (n + k + 1 : ℕ) : ℝ≥0) := by
  simp [slideTimes]

/-- The times of the slide depend continuously on the slide time and on the tuple. -/
private theorem continuous_slideTimes {n k : ℕ} {δ : Fin (n + 1) → ℝ} (hδ : ∀ i, δ i < r)
    (j : Fin (n + k + 1)) :
    Continuous fun x : unitInterval × cyclicDistanceCut (X := M) δ ↦
      slideTimes hr hδ x.1 x.2 j := by
  -- The vertex times are partial sums of continuous functions of the tuple.
  have hpartial : Continuous fun q : cyclicDistanceCut (X := M) δ ↦
      Fin.partialSum (fun l ↦ nnDist (q.val l) (q.val (l + 1))) (Fin.castSucc ⟨j - k, by omega⟩) :=
    Continuous.finPartialSum (fun _ ↦ ((continuous_apply _).comp continuous_subtypeVal).nnDist
      ((continuous_apply _).comp continuous_subtypeVal)) _
  refine ((unitInterval.toNNReal_continuous.comp (unitInterval.continuous_symm.comp
    continuous_fst)).mul (hpartial.comp continuous_snd)).add
    ((unitInterval.toNNReal_continuous.comp continuous_fst).mul ?_)
  exact (MooreFreeLoopSpace.continuous_length.comp
    ((map_continuous (cyclicDistanceCutBrokenGeodesic hr hδ)).comp continuous_snd)).mul
    continuous_const

/-- The samples of the broken geodesic through {lean}`q` at the times of the slide lie in the
distance cut. -/
private theorem slide_mem_cyclicDistanceCut {n k : ℕ} {δ : Fin (n + 1) → ℝ}
    {δ' : Fin (n + k + 1) → ℝ} (hδ : ∀ i, δ i < r)
    (hδδ' : ∀ j : Fin (n + k + 1), δ ⟨j - k, by omega⟩ ≤ δ' j)
    (hm : ∀ j, ∑ i, δ i ≤ ((n + k + 1 : ℕ) : ℝ) * δ' j) (s : unitInterval)
    (q : cyclicDistanceCut (X := M) δ) :
    (fun j ↦ (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath (slideTimes hr hδ s q j)) ∈
      cyclicDistanceCut δ' := by
  have hL := length_cyclicDistanceCutBrokenGeodesic_le hr hδ q
  have hvertex : (fun j : Fin (n + k + 1) ↦
      Fin.partialSum (fun i ↦ nnDist (q.val i) (q.val (i + 1)))
        (Fin.castSucc ⟨j - k, by omega⟩)) ∈
        cyclicDistanceCutTimes (cyclicDistanceCutBrokenGeodesic hr hδ q).length δ' := by
    rw [cyclicDistanceCutBrokenGeodesic_apply, length_brokenGeodesicLoop_eq_partialSum]
    exact partialSum_mem_cyclicDistanceCutTimes hδδ' q.property
  have hLip : LipschitzWith 1 (cyclicDistanceCutBrokenGeodesic hr hδ q).toMoorePath := by
    rw [cyclicDistanceCutBrokenGeodesic_apply]
    exact lipschitzWith_brokenGeodesicLoop hr _ _ _
  exact MooreFreeLoopSpace.apply_mem_cyclicDistanceCut hLip (combo_mem_cyclicDistanceCutTimes
    hvertex (mul_div_mem_cyclicDistanceCutTimes fun j ↦ hL.trans (hm j)) s)

/-- *Sliding the sampled vertices along the broken geodesics.* For cut-offs $`\delta i < r` with
$`\delta (j - k) \le \delta' j` and $`\sum_i \delta(i) \le (n + k + 1) \cdot \delta'(j)` for every
$`j`, the homotopy of maps from the distance cut with cut-offs {lean}`δ` to the one with cut-offs
{lean}`δ'` from the iterate $`\iota^{n+k-1} \circ \cdots \circ \iota^n` repeating the first vertex
{lean}`k` more times ({name}`TauCeti.cyclicDistanceCutRepeatFirstIterate`) to the samples
$`\operatorname{ev}_{n+k+1} \circ \operatorname{geo}^n` of the broken geodesics
({name}`TauCeti.Manifold.cyclicDistanceCutSampleBrokenGeodesic`). At time $`s` it evaluates the
broken geodesic through $`q` at the times $`(1 - s) a_j + s b_j`, where $`a_j` is the time at which
it passes through the $`j`-th vertex of $`(q_0, \ldots, q_0, q_1, \ldots, q_n)` and
$`b_j = L j / (n + k + 1)` for its length $`L`. -/
def cyclicDistanceCutSampleBrokenGeodesicHomotopy {n k : ℕ} {δ : Fin (n + 1) → ℝ}
    {δ' : Fin (n + k + 1) → ℝ} (hδ : ∀ i, δ i < r)
    (hδδ' : ∀ j : Fin (n + k + 1), δ ⟨j - k, by omega⟩ ≤ δ' j)
    (hm : ∀ j, ∑ i, δ i ≤ ((n + k + 1 : ℕ) : ℝ) * δ' j) :
    (cyclicDistanceCutRepeatFirstIterate (X := M) k hδδ').Homotopy
      (cyclicDistanceCutSampleBrokenGeodesic hr hδ (n + k) hm) where
  toFun x := ⟨fun j ↦ (cyclicDistanceCutBrokenGeodesic hr hδ x.2).toMoorePath
      (slideTimes hr hδ x.1 x.2 j), slide_mem_cyclicDistanceCut hr hδ hδδ' hm x.1 x.2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun j ↦
    (MooreFreeLoopSpace.continuous_toMoorePath.comp
      ((map_continuous (cyclicDistanceCutBrokenGeodesic hr hδ)).comp continuous_snd)).moorePath_eval
      (continuous_slideTimes hr hδ j)) _
  map_zero_left q := by
    ext j
    simp only [slideTimes_zero, cyclicDistanceCutBrokenGeodesic_apply,
      brokenGeodesicLoop_apply_partialSum, coe_cyclicDistanceCutRepeatFirstIterate_apply]
  map_one_left q := by
    ext j
    simp only [slideTimes_one, coe_cyclicDistanceCutSampleBrokenGeodesic_apply,
      MoorePath.sample_apply, MooreFreeLoopSpace.length_toMoorePath]

/-- At $`p = (s, q)`, the {lean}`j`-th vertex of the slide is the broken geodesic through $`q`
evaluated at the {lean}`j`-th time of the slide at $`s`. -/
theorem coe_cyclicDistanceCutSampleBrokenGeodesicHomotopy_apply {n k : ℕ}
    {δ : Fin (n + 1) → ℝ} {δ' : Fin (n + k + 1) → ℝ} (hδ : ∀ i, δ i < r)
    (hδδ' : ∀ j : Fin (n + k + 1), δ ⟨j - k, by omega⟩ ≤ δ' j)
    (hm : ∀ j, ∑ i, δ i ≤ ((n + k + 1 : ℕ) : ℝ) * δ' j)
    (p : unitInterval × cyclicDistanceCut (X := M) δ) (j : Fin (n + k + 1)) :
    (cyclicDistanceCutSampleBrokenGeodesicHomotopy hr hδ hδδ' hm p : Fin (n + k + 1) → M) j =
      (cyclicDistanceCutBrokenGeodesic hr hδ p.2).toMoorePath (slideTimes hr hδ p.1 p.2 j) :=
  (rfl)

/-- *The slide keeps the first vertex.* For the vertex $`0` both families of times are $`0`, so at
every time of the slide the first vertex is the base point $`q_0` of the broken geodesic through
$`q`. So the slide restricts to the tuples with a prescribed first vertex. -/
@[simp]
theorem coe_cyclicDistanceCutSampleBrokenGeodesicHomotopy_apply_zero {n k : ℕ}
    {δ : Fin (n + 1) → ℝ} {δ' : Fin (n + k + 1) → ℝ} (hδ : ∀ i, δ i < r)
    (hδδ' : ∀ j : Fin (n + k + 1), δ ⟨j - k, by omega⟩ ≤ δ' j)
    (hm : ∀ j, ∑ i, δ i ≤ ((n + k + 1 : ℕ) : ℝ) * δ' j)
    (p : unitInterval × cyclicDistanceCut (X := M) δ) :
    (cyclicDistanceCutSampleBrokenGeodesicHomotopy hr hδ hδδ' hm p : Fin (n + k + 1) → M) 0 =
      p.2.val 0 := by
  have h0 : slideTimes hr hδ p.1 p.2 (0 : Fin (n + k + 1)) = 0 := by
    simp [slideTimes]
  rw [coe_cyclicDistanceCutSampleBrokenGeodesicHomotopy_apply, h0]
  simp [← MoorePath.source_def]

/-- *$`\iota^{n+k-1} \circ \cdots \circ \iota^n
\simeq \operatorname{ev}_{n+k+1} \circ \operatorname{geo}^n`.*
For cut-offs $`\delta i < r` with $`\delta (j - k) \le \delta' j` and
$`\sum_i \delta(i) \le (n + k + 1) \cdot \delta'(j)` for every $`j`, repeating the first vertex
{lean}`k` more times and sampling the broken geodesics at $`n + k + 1` equally spaced times are
homotopic maps from the distance cut with cut-offs {lean}`δ` to the one with cut-offs {lean}`δ'`. -/
theorem homotopic_cyclicDistanceCutRepeatFirstIterate_sampleBrokenGeodesic {n k : ℕ}
    {δ : Fin (n + 1) → ℝ} {δ' : Fin (n + k + 1) → ℝ} (hδ : ∀ i, δ i < r)
    (hδδ' : ∀ j : Fin (n + k + 1), δ ⟨j - k, by omega⟩ ≤ δ' j)
    (hm : ∀ j, ∑ i, δ i ≤ ((n + k + 1 : ℕ) : ℝ) * δ' j) :
    (cyclicDistanceCutRepeatFirstIterate (X := M) k hδδ').Homotopic
      (cyclicDistanceCutSampleBrokenGeodesic hr hδ (n + k) hm) :=
  ⟨cyclicDistanceCutSampleBrokenGeodesicHomotopy hr hδ hδδ' hm⟩

end Cut

end TauCeti.Manifold
