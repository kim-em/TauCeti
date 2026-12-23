/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OpenSimplex.Chart
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.LocalDegree
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.EuclideanNeighborhoodRetract
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
import TauCeti.Topology.Algebra.Module.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# Hopf's modification of a self-map of a polyhedron

Let $`K` be an abstract simplicial complex whose faces have fewer than $`1 / \varepsilon` vertices,
for some $`\varepsilon > 0`; a complex of dimension $`d` admits every
$`0 < \varepsilon < 1 / (d + 1)`. Lowering every barycentric coordinate of a point $`x` of $`|K|` by
$`\varepsilon`, cutting off at $`0` and renormalizing gives a point $`R(x)` of the closed simplex
carrying $`x`:

$`R(x)(v) = \frac{(x(v) - \varepsilon)^+}{\sum_w (x(w) - \varepsilon)^+}`

({forward}`AbstractSimplicialComplex.hopfCompression`). Some coordinate of $`x` is at least the
reciprocal of the number of vertices of its carrier, hence larger than $`\varepsilon`, so the
denominator is positive. The map $`R` is continuous for the weak topology, homotopic to the identity
by the straight-line homotopy inside each closed simplex, and it compresses: near any point $`x`,
all coordinates outside the support of $`x` are smaller than $`\varepsilon`, so $`R` maps a
neighbourhood of $`x` into the closed simplex carrying $`x`
({forward}`AbstractSimplicialComplex.eventually_support_hopfCompression_subset`). In particular $`R`
maps a neighbourhood of every skeleton $`|K^{(n)}|` into $`|K^{(n)}|`.

For a continuous self-map $`g` of $`|K|`, its *Hopf modification* is $`\psi = R \circ g`
({forward}`AbstractSimplicialComplex.hopfModification`). It is homotopic to $`g` through maps whose
values stay in the closed simplex carrying the value of $`g`
({forward}`AbstractSimplicialComplex.hopfModificationHomotopy`). When $`g` preserves the skeleta, as
the realization of a simplicial approximation does, so do $`\psi` and the homotopy, and moreover
$`\psi` maps an open neighbourhood of each skeleton $`|K^{(n)}|` into $`|K^{(n)}|`
({forward}`AbstractSimplicialComplex.exists_isOpen_subset_mapsTo_hopfModification`). Consequently a
fixed point of $`\psi` in that neighbourhood lies in $`|K^{(n)}|`, and the fixed points of $`\psi`
in the open simplex of a face $`\sigma`, the points with support exactly $`\sigma`, form a compact
set: they are the fixed points $`x` with support in $`\sigma` at which every coordinate $`g(x)(v)`,
$`v \in \sigma`, is at least $`\varepsilon`
({forward}`AbstractSimplicialComplex.isCompact_setOf_hopfModification_apply_eq_and_support_eq`).
They stay away from the boundary of the simplex.

Hopf's modification of a simplicial approximation deforms it so that its fixed points can be counted
simplex by simplex, which is the geometric half of the simplicial proof of the Lefschetz–Hopf fixed
point theorem. The version here does this by compressing neighbourhoods of the skeleta rather than
by placing isolated fixed points: if a skeleton-preserving $`\psi` maps an open neighbourhood $`V`
of $`|K^{(n-1)}|` into $`|K^{(n-1)}|`, then the fixed points of $`\psi` on $`|K^{(n)}|` lying in
$`V` are fixed points of the restriction of $`\psi` to $`|K^{(n-1)}|`, and the others lie in the
open $`n`-simplices, in compact sets away from their boundaries, where no transverse direction
remains.

*The fixed-point index.* For a skeleton-preserving $`g`, the fixed points of $`\psi` in the open
simplex of a face $`\sigma` are isolated from its other fixed points by an open set
({forward}`AbstractSimplicialComplex.hopfSimplexNeighborhood`), on which $`\psi` has a fixed-point
index $`i_{\sigma}(\psi)` ({forward}`AbstractSimplicialComplex.hopfSimplexIndex`), Dold's index
{name}`ContinuousMap.retractFixedPointIndex` of $`|K|`. Any open set whose fixed points are exactly
those with support $`\sigma` gives the same index
({forward}`AbstractSimplicialComplex.retractFixedPointIndex_eq_hopfSimplexIndex`). For a complex on
a finite vertex type, $`|K|` is a compact Euclidean neighbourhood retract, and by additivity the
fixed-point index of $`\psi` is the sum of these interior indices,

$`i(\psi) = \sum_{\sigma} i_{\sigma}(\psi)`

({forward}`AbstractSimplicialComplex.globalFixedPointIndex_hopfModification_eq_sum_hopfSimplexIndex`).
The interior index of a set $`\sigma` that is not a face of $`K` is $`0`
({forward}`AbstractSimplicialComplex.hopfSimplexIndex_eq_zero_of_notMem`). The same holds on each
skeleton: $`\psi` maps $`|K^{(n)}|` into itself, and the index of this restriction is the sum of the
$`i_{\sigma}(\psi)` over the faces of dimension at most $`n`
({forward}`AbstractSimplicialComplex.globalFixedPointIndex_eq_sum_hopfSimplexIndex_skeleton`),
because $`\psi` maps a neighbourhood of $`|K^{(n)}|` into $`|K^{(n)}|` and the index of a map into a
subspace is that of its restriction ({name}`ContinuousMap.retractFixedPointIndex_eq_of_mapsTo`).

*The interior index as a local degree.* Let $`p` be an ordered $`q`-simplex of $`K`, with vertex set
$`\sigma = \{p(0), \ldots, p(q)\}`. On the $`q`-skeleton, the open simplex of $`\sigma` has an
affine chart onto the open standard simplex of $`\mathbb{R}^q`
({name}`AbstractSimplicialComplex.openSimplexChart`), and $`\psi` maps a neighbourhood of its fixed
points in the open simplex into the skeleton. Read in this chart, $`\psi` sends the points near the
boundary of the simplex out of it, so its index is $`(-1)^q` times its local degree at the
barycentre ({name}`ContinuousMap.fixedPointIndex_eq_neg_one_pow_mul_localDegree`). Over the
barycentre, $`\psi` is $`g` followed by an orientation-preserving homothety that fixes the
barycentre. Hence the interior index is $`(-1)^q` times the local degree at the barycentre of $`g`
read in the chart, and in particular it does not depend on $`\varepsilon`

$`i_{\sigma}(\psi) = (-1)^q \cdot \deg_c G`

({forward}`AbstractSimplicialComplex.hopfSimplexIndex_eq_neg_one_pow_mul_localDegree`). The
computation of this local degree from the action of $`g` on the oriented simplex $`\sigma`, and the
resulting Lefschetz–Hopf trace formula, are not treated here.

## Main definitions

* {forward}`AbstractSimplicialComplex.hopfCompression`: the map $`R`, lowering the barycentric
  coordinates by $`\varepsilon` and renormalizing.
* {forward}`AbstractSimplicialComplex.hopfModification`: the Hopf modification $`R \circ g` of a
  self-map $`g`.
* {forward}`AbstractSimplicialComplex.hopfModificationHomotopy`: the straight-line homotopy from
  $`g` to its Hopf modification.
* {forward}`AbstractSimplicialComplex.hopfSimplexNeighborhood`: an open set isolating the fixed
  points of the Hopf modification in the open simplex of $`\sigma`.
* {forward}`AbstractSimplicialComplex.hopfSimplexIndex`: the fixed-point index of the Hopf
  modification on the open simplex of $`\sigma`.

## Main results

* {forward}`AbstractSimplicialComplex.support_hopfCompression`: the support of $`R(x)` consists of
  the vertices at which the coordinate of $`x` exceeds $`\varepsilon`.
* {forward}`AbstractSimplicialComplex.eventually_support_hopfCompression_subset`: $`R` maps a
  neighbourhood of $`x` into the closed simplex carrying $`x`.
* {forward}`AbstractSimplicialComplex.exists_isOpen_subset_mapsTo_hopfModification`: the Hopf
  modification of a skeleton-preserving map compresses a neighbourhood of each skeleton into it.
* {forward}`AbstractSimplicialComplex.isCompact_setOf_hopfModification_apply_eq_and_support_eq`: its
  fixed points in each open simplex form a compact set.
* {forward}`AbstractSimplicialComplex.retractFixedPointIndex_eq_hopfSimplexIndex`: the interior
  index of $`\sigma` is the index on any open set isolating the fixed points with support $`\sigma`.
* {forward}`AbstractSimplicialComplex.globalFixedPointIndex_hopfModification_eq_sum_hopfSimplexIndex`:
  the fixed-point index of the Hopf modification is the sum of its interior indices.
* {forward}`AbstractSimplicialComplex.globalFixedPointIndex_eq_sum_hopfSimplexIndex_skeleton`: the
  same on each skeleton.
* {forward}`AbstractSimplicialComplex.hopfSimplexIndex_eq_neg_one_pow_mul_localDegree`: the interior
  index of an ordered $`q`-simplex is $`(-1)^q` times the local degree at the barycentre of $`g`
  read in the chart of its open simplex.

## References

* H. Hopf, _Über die algebraische Anzahl von Fixpunkten_, Math. Z. 29 (1929), 493–524.
* A. Dold, _Lectures on Algebraic Topology_, Springer, 1972, Chapter VII, §6 (the Lefschetz–Hopf
  fixed point theorem).
-/

public section

noncomputable section

open Set Topology Filter

namespace AbstractSimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {ε : ℝ}

/-- The barycentric coordinates lowered by $`\varepsilon \ge 0` and cut off at $`0`. -/
private def truncate (hε₀ : 0 ≤ ε) (x : ι →₀ ℝ) : ι →₀ ℝ :=
  Finsupp.mapRange (fun t ↦ max (t - ε) 0) (max_eq_right (by linarith)) x

private theorem truncate_apply (hε₀ : 0 ≤ ε) (x : ι →₀ ℝ) (v : ι) :
    truncate hε₀ x v = max (x v - ε) 0 :=
  Finsupp.mapRange_apply

private theorem support_truncate_subset (hε₀ : 0 ≤ ε) (x : ι →₀ ℝ) :
    (truncate hε₀ x).support ⊆ x.support :=
  Finsupp.support_mapRange

/-- The sum of the truncated coordinates $`(x w - \varepsilon)^+`. -/
private def truncSum (ε : ℝ) (x : ι →₀ ℝ) : ℝ :=
  ∑ w ∈ x.support, max (x w - ε) 0

/-- The sum of the truncated coordinates may be taken over any finite set containing the
support. -/
private theorem truncSum_eq_sum_of_support_subset (hε₀ : 0 ≤ ε) {x : ι →₀ ℝ} {s : Finset ι}
    (hs : x.support ⊆ s) : truncSum ε x = ∑ w ∈ s, max (x w - ε) 0 := by
  refine Finset.sum_subset hs fun w _ hw ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hw]
  exact max_eq_right (by linarith)

/-- The truncated coordinates of a point of $`|K|` have positive sum: some coordinate exceeds
{lean}`ε`, since the coordinates sum to $`1` over the support, which has fewer than
$`1 / \varepsilon` elements. -/
private theorem truncSum_pos (hε : ∀ σ ∈ K, ε * σ.card < 1) (x : Realization K) :
    0 < truncSum ε x.val := by
  obtain ⟨v, hv, hlt⟩ : ∃ v ∈ x.val.support, ε < x.val v := by
    refine Finset.exists_lt_of_sum_lt ?_
    rw [Finset.sum_const, nsmul_eq_mul,
      Realization.sum_eq_one_of_support_subset K x (Finset.Subset.refl _), mul_comm]
    exact hε _ (support_mem K x)
  exact Finset.sum_pos' (fun _ _ ↦ le_max_right _ _) ⟨v, hv, lt_max_of_lt_left (by linarith)⟩

/-- The renormalized truncated coordinates form a point of $`|K|`, in the closed simplex
carrying {lean}`x`. -/
private theorem smul_truncate_mem (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1)
    (x : Realization K) :
    (truncSum ε x.val)⁻¹ • truncate hε₀.le x.val ∈ (standardGeometricComplex K).space := by
  classical
  have hpos := truncSum_pos hε x
  refine mem_realization_iff.2 ⟨x.val.support, support_mem K x, ?_⟩
  rw [Finset.coe_image]
  refine mem_standardSimplex_iff.2 ⟨fun v ↦ ?_, ?_, ?_⟩
  · rw [smul_apply, smul_eq_mul, truncate_apply]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (le_max_right _ _)
  · rw [Finsupp.sum_smul_index (fun _ ↦ rfl),
      Finsupp.sum_of_support_subset _ (support_truncate_subset hε₀.le x.val) _ (fun _ _ ↦ by
        simp), ← Finset.mul_sum]
    simp_rw [truncate_apply]
    exact inv_mul_cancel₀ hpos.ne'
  · exact (Finsupp.support_smul).trans (support_truncate_subset hε₀.le x.val)

/-- The underlying function of {forward}`AbstractSimplicialComplex.hopfCompression`. -/
private def compress (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1) (x : Realization K) :
    Realization K :=
  ⟨(truncSum ε x.val)⁻¹ • truncate hε₀.le x.val, smul_truncate_mem hε₀ hε x⟩

private theorem compress_apply (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1) (x : Realization K)
    (v : ι) : (compress hε₀ hε x).val v = max (x.val v - ε) 0 / truncSum ε x.val := by
  simp only [compress, smul_apply, smul_eq_mul, truncate_apply]
  exact inv_mul_eq_div _ _

private theorem support_compress_subset (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1)
    (x : Realization K) : (compress hε₀ hε x).val.support ⊆ x.val.support :=
  (Finsupp.support_smul).trans (support_truncate_subset hε₀.le x.val)

private theorem continuous_compress (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1) :
    Continuous (compress hε₀ hε) := by
  -- Test continuity on each closed simplex. Over the simplex of `σ` the map only uses the
  -- vertices of `σ`, where the weak topology of `|K|` is the coordinate topology.
  refine continuous_iff_faceInclusion.mpr fun σ ↦ ?_
  have hs := isCompact_setOf_support_subset K (σ.val : Set ι) σ.val.finite_toSet
  have hsupp (z : StandardSimplex σ.val) : (faceInclusion K σ z).val.support ⊆ σ.val := by
    rw [faceInclusion_val]
    exact StandardSimplex.support_subset z
  let F : StandardSimplex σ.val → {y : Realization K | (y.val.support : Set ι) ⊆ σ.val} :=
    fun z ↦ ⟨compress hε₀ hε (faceInclusion K σ z), by
      exact_mod_cast (support_compress_subset hε₀ hε _).trans (hsupp z)⟩
  have hc (w : ι) : Continuous fun z : StandardSimplex σ.val ↦ (faceInclusion K σ z).val w :=
    (continuous_apply w).comp ((continuous_realization_coe K).comp (continuous_faceInclusion K σ))
  have hF : Continuous F := by
    refine (isClosedEmbedding_realization_coe_restrict K hs).isEmbedding.continuous_iff.mpr ?_
    refine continuous_pi fun v ↦ ?_
    have hden : Continuous fun z : StandardSimplex σ.val ↦
        ∑ w ∈ σ.val, max ((faceInclusion K σ z).val w - ε) 0 :=
      continuous_finsetSum _ fun w _ ↦ ((hc w).sub continuous_const).max continuous_const
    have hnum : Continuous fun z : StandardSimplex σ.val ↦
        max ((faceInclusion K σ z).val v - ε) 0 :=
      ((hc v).sub continuous_const).max continuous_const
    refine (hnum.div hden fun z ↦ ?_).congr fun z ↦ ?_
    · rw [← truncSum_eq_sum_of_support_subset hε₀.le (hsupp z)]
      exact (truncSum_pos hε _).ne'
    · simp only [Function.comp_apply, F]
      rw [compress_apply, truncSum_eq_sum_of_support_subset hε₀.le (hsupp z)]
      rfl
  exact continuous_subtypeVal.comp hF

/-- *Hopf's compression* of $`|K|`: lower every barycentric coordinate by {lean}`ε`, cut off at $`0`
and renormalize, $`R(x)(v) = \frac{(x(v) - \varepsilon)^+}{\sum_w (x(w) - \varepsilon)^+}`. Every
face of {lean}`K` is required to have fewer than $`1 / \varepsilon` vertices, so that some
coordinate of each point exceeds {lean}`ε`. The point $`R(x)` lies in the closed simplex carrying
$`x` ({forward}`AbstractSimplicialComplex.support_hopfCompression`), and $`R` maps a neighbourhood
of $`x` into that simplex
({forward}`AbstractSimplicialComplex.eventually_support_hopfCompression_subset`). -/
def hopfCompression (K : AbstractSimplicialComplex ι) (hε₀ : 0 < ε)
    (hε : ∀ σ ∈ K, ε * σ.card < 1) : C(Realization K, Realization K) where
  toFun := compress hε₀ hε
  continuous_toFun := continuous_compress hε₀ hε

variable (hε₀ : 0 < ε) (hε : ∀ σ ∈ K, ε * σ.card < 1)

/-- The barycentric coordinates of Hopf's compression. -/
@[simp]
theorem hopfCompression_apply (x : Realization K) (v : ι) :
    (hopfCompression K hε₀ hε x).val v =
      max (x.val v - ε) 0 / ∑ w ∈ x.val.support, max (x.val w - ε) 0 :=
  compress_apply hε₀ hε x v

/-- The support of $`R(x)` consists of the vertices at which the coordinate of {lean}`x` exceeds
{lean}`ε`. -/
theorem support_hopfCompression (x : Realization K) :
    (hopfCompression K hε₀ hε x).val.support = {v ∈ x.val.support | ε < x.val v} := by
  ext v
  have hpos := truncSum_pos hε x
  unfold truncSum at hpos
  rw [Finsupp.mem_support_iff, Finset.mem_filter, Finsupp.mem_support_iff, hopfCompression_apply,
    div_ne_zero_iff, and_iff_left hpos.ne']
  constructor
  · intro h
    have hlt : ε < x.val v := by
      by_contra! hle
      exact h (max_eq_right (by linarith))
    exact ⟨(hε₀.trans hlt).ne', hlt⟩
  · rintro ⟨-, hlt⟩
    exact (lt_max_of_lt_left (by linarith)).ne'

/-- Hopf's compression keeps every point in the closed simplex carrying it. -/
theorem support_hopfCompression_subset (x : Realization K) :
    (hopfCompression K hε₀ hε x).val.support ⊆ x.val.support :=
  support_compress_subset hε₀ hε x

/-- A barycentric coordinate of $`R(y)` is positive exactly when the coordinate of {lean}`y` exceeds
{lean}`ε`. -/
theorem hopfCompression_apply_pos_iff (y : Realization K) (v : ι) :
    0 < (hopfCompression K hε₀ hε y).val v ↔ ε < y.val v := by
  rw [(Realization.nonneg K _ v).lt_iff_ne', ← Finsupp.mem_support_iff, support_hopfCompression,
    Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨And.right, fun h ↦ ⟨(hε₀.trans h).ne', h⟩⟩

/-- On the open simplex of {lean}`σ`, where every coordinate exceeds {lean}`ε`, Hopf's compression
is the homothety $`y \mapsto (y - \varepsilon) / (1 - \#\sigma \, \varepsilon)` of barycentric
coordinates. -/
theorem hopfCompression_apply_of_support_eq {σ : Finset ι} {y : Realization K}
    (hy : y.val.support = σ) (hlt : ∀ v ∈ σ, ε < y.val v) {v : ι} (hv : v ∈ σ) :
    (hopfCompression K hε₀ hε y).val v = (y.val v - ε) / (1 - σ.card * ε) := by
  rw [hopfCompression_apply, max_eq_left (sub_nonneg.2 (hlt v hv).le), hy,
    Finset.sum_congr rfl fun w hw ↦ max_eq_left (sub_nonneg.2 (hlt w hw).le),
    Finset.sum_sub_distrib, Realization.sum_eq_one_of_support_subset K y hy.subset]
  simp

/-- *Hopf's compression maps a neighbourhood of a point into the closed simplex carrying it.* Near
{lean}`x`, every coordinate outside the support of {lean}`x` is smaller than {lean}`ε`, and is
therefore cut off. -/
theorem eventually_support_hopfCompression_subset (x : Realization K) :
    ∀ᶠ y in 𝓝 x, (hopfCompression K hε₀ hε y).val.support ⊆ x.val.support := by
  have hx : x ∈ {y : Realization K | ∀ v ∉ x.val.support, y.val v < ε} := fun v hv ↦ by
    rw [Finsupp.notMem_support_iff.mp hv]
    exact hε₀
  filter_upwards [(K.isOpen_setOf_forall_notMem_lt x.val.support ε).mem_nhds hx] with y hy v hv
  rw [support_hopfCompression, Finset.mem_filter] at hv
  by_contra h
  exact (hy v h).not_gt hv.2

variable (g : C(Realization K, Realization K))

/-- The *Hopf modification* $`R \circ g` of a continuous self-map {lean}`g` of $`|K|`, where $`R` is
Hopf's compression ({name}`AbstractSimplicialComplex.hopfCompression`). It is homotopic to {lean}`g`
({forward}`AbstractSimplicialComplex.hopfModificationHomotopy`), and when {lean}`g` preserves the
skeleta it maps a neighbourhood of each skeleton into that skeleton
({forward}`AbstractSimplicialComplex.exists_isOpen_subset_mapsTo_hopfModification`). -/
def hopfModification : C(Realization K, Realization K) :=
  (hopfCompression K hε₀ hε).comp g

@[simp]
theorem hopfModification_apply (x : Realization K) :
    hopfModification hε₀ hε g x = hopfCompression K hε₀ hε (g x) :=
  (rfl)

/-- The Hopf modification of {lean}`g` takes values in the closed simplices carrying the values of
{lean}`g`. -/
theorem support_hopfModification_subset (x : Realization K) :
    (hopfModification hε₀ hε g x).val.support ⊆ (g x).val.support :=
  support_hopfCompression_subset hε₀ hε (g x)

/-- The *straight-line homotopy from {lean}`g` to its Hopf modification*, inside the closed simplex
carrying each value of {lean}`g` ({name}`AbstractSimplicialComplex.affineHomotopy`). -/
def hopfModificationHomotopy [DecidableEq ι] : g.Homotopy (hopfModification hε₀ hε g) :=
  affineHomotopy g (hopfModification hε₀ hε g) fun x ↦ by
    rw [Finset.union_eq_left.mpr (support_hopfModification_subset hε₀ hε g x)]
    exact support_mem K (g x)

/-- The values of the homotopy from {lean}`g` to its Hopf modification: the point at parameter
{lean}`t` on the segment from {lean}`g x` to its Hopf modification. -/
@[simp]
theorem coe_hopfModificationHomotopy_apply [DecidableEq ι] (t : unitInterval) (x : Realization K) :
    (hopfModificationHomotopy hε₀ hε g (t, x)).val =
      AffineMap.lineMap (g x).val (hopfModification hε₀ hε g x).val (t : ℝ) :=
  coe_affineHomotopy_apply _ _ _ t x

/-- The homotopy from {lean}`g` to its Hopf modification stays in the closed simplex carrying the
value of {lean}`g`. -/
theorem support_hopfModificationHomotopy_subset [DecidableEq ι] (t : unitInterval)
    (x : Realization K) :
    (hopfModificationHomotopy hε₀ hε g (t, x)).val.support ⊆ (g x).val.support := by
  rw [coe_hopfModificationHomotopy_apply, AffineMap.lineMap_apply_module]
  refine Finsupp.support_add.trans (Finset.union_subset Finsupp.support_smul ?_)
  exact Finsupp.support_smul.trans (support_hopfModification_subset hε₀ hε g x)

/-- Near a point {lean}`x`, the Hopf modification of {lean}`g` takes values in the closed simplex
carrying {lean}`g x`. -/
theorem eventually_support_hopfModification_subset (x : Realization K) :
    ∀ᶠ y in 𝓝 x, (hopfModification hε₀ hε g y).val.support ⊆ (g x).val.support :=
  g.continuous.continuousAt.eventually (eventually_support_hopfCompression_subset hε₀ hε (g x))

variable {g}

/-- The Hopf modification of a skeleton-preserving map preserves the skeleta. -/
theorem card_support_hopfModification_le
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) (x : Realization K) :
    (hopfModification hε₀ hε g x).val.support.card ≤ x.val.support.card :=
  (Finset.card_le_card (support_hopfModification_subset hε₀ hε g x)).trans (hg x)

/-- The homotopy from a skeleton-preserving map to its Hopf modification preserves the
skeleta. -/
theorem card_support_hopfModificationHomotopy_le [DecidableEq ι]
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) (t : unitInterval)
    (x : Realization K) :
    (hopfModificationHomotopy hε₀ hε g (t, x)).val.support.card ≤ x.val.support.card :=
  (Finset.card_le_card (support_hopfModificationHomotopy_subset hε₀ hε g t x)).trans (hg x)

/-- Near a point {lean}`x`, the Hopf modification of a skeleton-preserving map takes values in the
skeleton containing {lean}`x`. -/
theorem eventually_card_support_hopfModification_le
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) (x : Realization K) :
    ∀ᶠ y in 𝓝 x, (hopfModification hε₀ hε g y).val.support.card ≤ x.val.support.card := by
  filter_upwards [eventually_support_hopfModification_subset hε₀ hε g x] with y hy
  exact (Finset.card_le_card hy).trans (hg x)

/-- *The Hopf modification of a skeleton-preserving map compresses a neighbourhood of each skeleton
into it*: there is an open set $`U` containing the {lean}`n`-skeleton $`|K^{(n)}|`, the points with
at most $`n + 1` nonzero coordinates, which the Hopf modification maps into $`|K^{(n)}|`. -/
theorem exists_isOpen_subset_mapsTo_hopfModification
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) (n : ℕ) :
    ∃ U : Set (Realization K), IsOpen U ∧ {x | x.val.support.card ≤ n + 1} ⊆ U ∧
      MapsTo (hopfModification hε₀ hε g) U {x | x.val.support.card ≤ n + 1} := by
  refine ⟨interior (hopfModification hε₀ hε g ⁻¹' {x | x.val.support.card ≤ n + 1}),
    isOpen_interior, fun x hx ↦ mem_interior_iff_mem_nhds.mpr ?_,
    (mapsTo_preimage _ _).mono_left interior_subset⟩
  filter_upwards [eventually_card_support_hopfModification_le hε₀ hε hg x] with y hy
  exact hy.trans hx

/-- A fixed point of the Hopf modification of a skeleton-preserving map {lean}`g` has support
{lean}`σ` exactly when its support lies in {lean}`σ` and every coordinate $`g(x)(v)`,
$`v \in \sigma`, is at least {lean}`ε`. -/
theorem support_eq_iff_of_hopfModification_apply_eq
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) {x : Realization K}
    (hx : hopfModification hε₀ hε g x = x) (σ : Finset ι) :
    x.val.support = σ ↔ x.val.support ⊆ σ ∧ ∀ v ∈ σ, ε ≤ (g x).val v := by
  have hsupp : x.val.support = {v ∈ (g x).val.support | ε < (g x).val v} := by
    conv_lhs => rw [← hx]
    exact support_hopfCompression hε₀ hε (g x)
  constructor
  · rintro rfl
    refine ⟨Finset.Subset.refl _, fun v hv ↦ ?_⟩
    rw [hsupp, Finset.mem_filter] at hv
    exact hv.2.le
  · rintro ⟨hsub, hle⟩
    -- The vertices of `σ` lie in the support of `g x`, which has at most as many vertices as
    -- the support of `x`.
    have hσ : σ ⊆ (g x).val.support := fun v hv ↦
      Finsupp.mem_support_iff.mpr (hε₀.trans_le (hle v hv)).ne'
    exact Finset.eq_of_subset_of_card_le hsub ((Finset.card_le_card hσ).trans (hg x))

/-- *The fixed points of the Hopf modification in an open simplex form a compact set.* For a
skeleton-preserving {lean}`g`, the fixed points of its Hopf modification with support exactly
{lean}`σ`, the fixed points in the open simplex of {lean}`σ`, are the fixed points with support in
{lean}`σ` at which every coordinate $`g(x)(v)`, $`v \in \sigma`, is at least {lean}`ε`; this set is
closed in the compact closed simplex of {lean}`σ`. -/
theorem isCompact_setOf_hopfModification_apply_eq_and_support_eq
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) (σ : Finset ι) :
    IsCompact {x : Realization K | hopfModification hε₀ hε g x = x ∧ x.val.support = σ} := by
  have hc (v : ι) : Continuous fun x : Realization K ↦ (g x).val v :=
    (continuous_apply v).comp ((continuous_realization_coe K).comp g.continuous)
  have hclosed : IsClosed ({x : Realization K | hopfModification hε₀ hε g x = x} ∩
      ⋂ v ∈ σ, {x : Realization K | ε ≤ (g x).val v}) :=
    (isClosed_eq (hopfModification hε₀ hε g).continuous continuous_id).inter
      (isClosed_biInter fun v _ ↦ isClosed_le continuous_const (hc v))
  convert (isCompact_setOf_support_subset K (σ : Set ι) σ.finite_toSet).inter_right hclosed
    using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.coe_subset]
  constructor
  · rintro ⟨hx, hσ⟩
    exact ⟨((support_eq_iff_of_hopfModification_apply_eq hε₀ hε hg hx σ).mp hσ).1, hx,
      ((support_eq_iff_of_hopfModification_apply_eq hε₀ hε hg hx σ).mp hσ).2⟩
  · rintro ⟨hsub, hx, hle⟩
    exact ⟨hx, (support_eq_iff_of_hopfModification_apply_eq hε₀ hε hg hx σ).mpr ⟨hsub, hle⟩⟩

/-! ### The fixed-point index of the Hopf modification -/

section FixedPointIndex

open ContinuousMap TopologicalSpace

variable (g)

/-- The *neighbourhood of the open simplex of {lean}`σ`* for the Hopf modification $`\psi` of
{lean}`g`: the points at which every coordinate on {lean}`σ` is positive and near which $`\psi`
takes values in the skeleton of the dimension of {lean}`σ`, the points with at most {lean}`σ.card`
nonzero coordinates. When {lean}`g` preserves the skeleta, the fixed points of $`\psi` in it are
exactly its fixed points in the open simplex of {lean}`σ`
({forward}`AbstractSimplicialComplex.mem_hopfSimplexNeighborhood_iff_support_eq`). -/
def hopfSimplexNeighborhood (σ : Finset ι) : Opens (Realization K) :=
  ⟨interior (hopfModification hε₀ hε g ⁻¹' {y | y.val.support.card ≤ σ.card}) ∩
      {x | ∀ v ∈ σ, 0 < x.val v}, isOpen_interior.inter <| by
    convert K.isOpen_biInter_openStarRealization σ using 1
    ext
    simp⟩

/-- Membership in the neighbourhood of the open simplex of {lean}`σ`. -/
@[simp]
theorem mem_hopfSimplexNeighborhood {σ : Finset ι} {x : Realization K} :
    x ∈ hopfSimplexNeighborhood hε₀ hε g σ ↔
      x ∈ interior (hopfModification hε₀ hε g ⁻¹' {y | y.val.support.card ≤ σ.card}) ∧
        ∀ v ∈ σ, 0 < x.val v :=
  Iff.rfl

/-- The *fixed-point index of the Hopf modification on the open simplex of {lean}`σ`*: the index of
the Hopf modification $`\psi` of {lean}`g` on
{name}`AbstractSimplicialComplex.hopfSimplexNeighborhood`. When {lean}`g` preserves the skeleta, it
is the index of $`\psi` on any open set whose fixed points are exactly the fixed points of $`\psi`
in the open simplex of {lean}`σ`
({forward}`AbstractSimplicialComplex.retractFixedPointIndex_eq_hopfSimplexIndex`), and these indices
add up to the fixed-point index of $`\psi`
({forward}`AbstractSimplicialComplex.globalFixedPointIndex_hopfModification_eq_sum_hopfSimplexIndex`).
It is $`0` when {lean}`σ` is not a face of {lean}`K`
({forward}`AbstractSimplicialComplex.hopfSimplexIndex_eq_zero_of_notMem`). -/
def hopfSimplexIndex (σ : Finset ι) : ℤ :=
  ((hopfModification hε₀ hε g).comp ⟨((↑) : hopfSimplexNeighborhood hε₀ hε g σ → Realization K),
    continuous_subtypeVal⟩).retractFixedPointIndex

variable {g}

/-- The fixed-point index of the Hopf modification on the open simplex of {lean}`σ` is $`0` when
{lean}`σ` is not a face of {lean}`K`: the neighbourhood of that open simplex is then empty, because
the support of each of its points contains {lean}`σ`, and the support of the value of the Hopf
modification at it has at most {lean}`σ.card` elements. -/
theorem hopfSimplexIndex_eq_zero_of_notMem {σ : Finset ι} (hσ : σ ∉ K) :
    hopfSimplexIndex hε₀ hε g σ = 0 := by
  refine retractFixedPointIndex_eq_zero_of_forall_ne _ fun x _ ↦ ?_
  obtain ⟨hxi, hpos⟩ := (mem_hopfSimplexNeighborhood hε₀ hε g).mp x.property
  have hsub : σ ⊆ (x : Realization K).val.support :=
    fun v hv ↦ Finsupp.mem_support_iff.mpr (hpos v hv).ne'
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · -- For `σ = ∅`, the value of the Hopf modification would have empty support.
    have hcard : (hopfModification hε₀ hε g x).val.support.card ≤ 0 := interior_subset hxi
    exact (Finset.card_pos.mpr
      (K.isRelLowerSet_faces (support_mem K (hopfModification hε₀ hε g x))).1).not_ge hcard
  · exact hσ ((K.isRelLowerSet_faces (support_mem K _)).2 hsub hne)

/-- When {lean}`g` preserves the skeleta, every point of the open simplex of {lean}`σ`, the points
with support {lean}`σ`, lies in the neighbourhood of that open simplex. -/
theorem mem_hopfSimplexNeighborhood_of_support_eq
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) {x : Realization K} {σ : Finset ι}
    (hx : x.val.support = σ) : x ∈ hopfSimplexNeighborhood hε₀ hε g σ := by
  subst hx
  exact ⟨mem_interior_iff_mem_nhds.mpr (eventually_card_support_hopfModification_le hε₀ hε hg x),
    fun v hv ↦ Realization.pos_of_mem_support K x hv⟩

/-- When {lean}`g` preserves the skeleta, a fixed point of its Hopf modification lies in the
neighbourhood of the open simplex of {lean}`σ` exactly when its support is {lean}`σ`. -/
theorem mem_hopfSimplexNeighborhood_iff_support_eq
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) {x : Realization K}
    (hx : hopfModification hε₀ hε g x = x) (σ : Finset ι) :
    x ∈ hopfSimplexNeighborhood hε₀ hε g σ ↔ x.val.support = σ := by
  refine ⟨fun hxσ ↦ ?_, mem_hopfSimplexNeighborhood_of_support_eq hε₀ hε hg⟩
  obtain ⟨hxi, hpos⟩ := (mem_hopfSimplexNeighborhood hε₀ hε g).mp hxσ
  have hcard : x.val.support.card ≤ σ.card := by
    simpa only [mem_preimage, hx, mem_ofPred_eq] using interior_subset hxi
  exact (Finset.eq_of_subset_of_card_le
    (fun v hv ↦ Finsupp.mem_support_iff.mpr (hpos v hv).ne') hcard).symm

/-- *The interior index of a simplex is the index on any isolating open set.* When {lean}`g`
preserves the skeleta, the fixed-point index of the Hopf modification $`\psi` of {lean}`g` on an
open set {lean}`U`, whose fixed points of $`\psi` are exactly the fixed points of $`\psi` with
support {lean}`σ`, is {name}`AbstractSimplicialComplex.hopfSimplexIndex`. -/
theorem retractFixedPointIndex_eq_hopfSimplexIndex
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) {σ : Finset ι}
    {U : Opens (Realization K)}
    (hU : ∀ x ∈ U, hopfModification hε₀ hε g x = x → x.val.support = σ)
    (hU' : ∀ x, hopfModification hε₀ hε g x = x → x.val.support = σ → x ∈ U) :
    ((hopfModification hε₀ hε g).comp ⟨((↑) : U → Realization K),
      continuous_subtypeVal⟩).retractFixedPointIndex = hopfSimplexIndex hε₀ hε g σ := by
  set N := hopfSimplexNeighborhood hε₀ hε g σ
  -- Both indices are the index on `U ∩ N`, which contains all the fixed points in `U` and in `N`.
  rw [hopfSimplexIndex, ← retractFixedPointIndex_comp_inclusion (V := U ⊓ N) inf_le_left
      ((hopfModification hε₀ hε g).comp ⟨((↑) : U → Realization K), continuous_subtypeVal⟩)
      fun x hx ↦ ⟨x.property, (mem_hopfSimplexNeighborhood_iff_support_eq hε₀ hε hg hx σ).mpr
        (hU x x.property hx)⟩,
    ← retractFixedPointIndex_comp_inclusion (V := U ⊓ N) inf_le_right
      ((hopfModification hε₀ hε g).comp ⟨((↑) : N → Realization K), continuous_subtypeVal⟩)
      fun x hx ↦ ⟨hU' x hx ((mem_hopfSimplexNeighborhood_iff_support_eq hε₀ hε hg hx σ).mp
        x.property), x.property⟩]
  -- Both restrictions to `U ⊓ N` send a point `x` to `ψ x`.
  exact congrArg _ (ContinuousMap.ext fun _ ↦ rfl)

/-- *The fixed-point index of the Hopf modification is the sum of its interior indices.* For a
complex on a finite vertex type and a skeleton-preserving self-map {lean}`g` of $`|K|`, the
fixed-point index of the Hopf modification $`\psi` of {lean}`g` is the sum over the simplices
$`\sigma` of the indices of $`\psi` on their open simplices. -/
theorem globalFixedPointIndex_hopfModification_eq_sum_hopfSimplexIndex [Fintype ι]
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) :
    (hopfModification hε₀ hε g).globalFixedPointIndex =
      ∑ σ : Finset ι, hopfSimplexIndex hε₀ hε g σ := by
  have : CompactSpace (⊤ : Opens (Realization K)) :=
    isCompact_iff_compactSpace.mp (by simpa using isCompact_univ)
  have hmem {x : Realization K} (hx : hopfModification hε₀ hε g x = x) (σ : Finset ι) :=
    mem_hopfSimplexNeighborhood_iff_support_eq hε₀ hε hg hx σ
  -- Each fixed point lies in the neighbourhood of the open simplex of its support, and only there.
  rw [globalFixedPointIndex_def]
  exact retractFixedPointIndex_eq_sum Finset.univ (fun _ ↦ le_top)
    ((hopfModification hε₀ hε g).comp ⟨_, continuous_subtypeVal⟩)
    (isClosed_eq (map_continuous _) continuous_subtypeVal).isCompact
    (fun x hx ↦ ⟨_, Finset.mem_univ _, (hmem hx _).mpr rfl⟩)
    fun x hx σ _ τ _ hσ hτ ↦ ((hmem hx σ).mp hσ).symm.trans ((hmem hx τ).mp hτ)

/-- *The fixed-point index of the Hopf modification on a skeleton.* For a complex on a finite vertex
type and a skeleton-preserving self-map {lean}`g` of $`|K|`, the Hopf modification {lean}`ψ` of
{lean}`g` maps the {lean}`n`-skeleton, the points with at most $`n + 1` nonzero coordinates, into
itself. The fixed-point index of this restriction is the sum of the indices of {lean}`ψ` on the open
simplices of dimension at most {lean}`n`. -/
theorem globalFixedPointIndex_eq_sum_hopfSimplexIndex_skeleton [Fintype ι]
    (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) (n : ℕ)
    {ψ : C({x : Realization K | x.val.support.card ≤ n + 1},
      {x : Realization K | x.val.support.card ≤ n + 1})}
    (hψ : ∀ x, (ψ x : Realization K) = hopfModification hε₀ hε g x) :
    ψ.globalFixedPointIndex = ∑ σ : Finset ι with σ.card ≤ n + 1, hopfSimplexIndex hε₀ hε g σ := by
  classical
  have := isEuclideanNeighborhoodRetract_setOf_card_support_le K n
  -- `ψ` is the restriction of the Hopf modification to the skeleton `S`, which it maps the open
  -- neighbourhood `V` of `S` into.
  obtain ⟨U, hUo, hSV, hVS⟩ := exists_isOpen_subset_mapsTo_hopfModification hε₀ hε hg n
  let V : Opens (Realization K) := ⟨U, hUo⟩
  have hfixS (x : V) (hx : hopfModification hε₀ hε g x = x) :
      (x : Realization K).val.support.card ≤ n + 1 := by
    have h := hVS x.property
    rwa [hx] at h
  have hmem {x : Realization K} (hx : hopfModification hε₀ hε g x = x) (σ : Finset ι) :=
    mem_hopfSimplexNeighborhood_iff_support_eq hε₀ hε hg hx σ
  rw [globalFixedPointIndex_def, retractFixedPointIndex_eq_of_mapsTo (U := V)
      (A := {x : Realization K | x.val.support.card ≤ n + 1})
      (f := (hopfModification hε₀ hε g).comp ⟨((↑) : V → Realization K), continuous_subtypeVal⟩)
      (fun _ ↦ rfl) le_rfl (fun x _ ↦ x.property) hVS
      (by ext a; simpa [V] using hSV a.property) fun a ↦ hψ a,
    retractFixedPointIndex_eq_sum {σ : Finset ι | σ.card ≤ n + 1}
      (W := fun σ ↦ hopfSimplexNeighborhood hε₀ hε g σ ⊓ V)
      (fun _ ↦ inf_le_right) _ ?_ (fun x hx ↦ ?_) fun x hx σ _ τ _ hσ hτ ↦
        ((hmem hx σ).mp hσ.1).symm.trans ((hmem hx τ).mp hτ.1)]
  · -- On the neighbourhood of a simplex of dimension at most `n`, cut down to `V`, the fixed
    -- points are those with support `σ`.
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    refine retractFixedPointIndex_eq_hopfSimplexIndex hε₀ hε hg
      (fun x hx hfx ↦ (hmem hfx σ).mp hx.1) fun x hfx hxσ ↦ ⟨(hmem hfx σ).mpr hxσ, hSV ?_⟩
    rw [mem_ofPred_eq, hxσ]
    exact (Finset.mem_filter.mp hσ).2
  · -- The fixed points in `V` are those in the skeleton, a closed subset of the compact space
    -- `|K|`.
    have : CompactSpace (⊤ : Opens (Realization K)) :=
      isCompact_iff_compactSpace.mp (by simpa using isCompact_univ)
    exact isCompact_setOf_comp_inclusion_apply_eq (le_top : V ≤ ⊤)
      ((hopfModification hε₀ hε g).comp ⟨_, continuous_subtypeVal⟩)
      (isClosed_eq (map_continuous _) continuous_subtypeVal).isCompact
      (isClosed_setOf_card_support_le K n) fun x hx ↦
        ⟨fun hxV ↦ hfixS ⟨x, hxV⟩ hx, fun hxS ↦ hSV hxS⟩
  · exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfixS x hx⟩, (hmem hx _).mpr rfl,
      x.property⟩

/-! ### The interior index as a local degree -/

section LocalDegree

variable [Finite ι] (hg : ∀ x, (g x).val.support.card ≤ x.val.support.card) {q : ℕ}
  {p : Fin (q + 1) ↪ ι} (hσ : Finset.univ.map p ∈ K) {V : Opens (Fin q → ℝ)}
  (hV : (V : Set (Fin q → ℝ)) = (openSimplexChart hσ).target ∩
    {z | ((openSimplexChart hσ).symm z : Realization K) ∈
        hopfSimplexNeighborhood hε₀ hε g (Finset.univ.map p) ∧
      ∀ j, 0 < (hopfModification hε₀ hε g ((openSimplexChart hσ).symm z)).val (p j)})
  {h : C(V, Fin q → ℝ)}
  (hh : ∀ z : V, h z = fun i ↦
    (hopfModification hε₀ hε g ((openSimplexChart hσ).symm z)).val (p i.succ))

include hg hV hh

/-- The interior index of the ordered simplex {lean}`p` is the fixed-point index of the Hopf
modification $`\psi` read in the chart of the open simplex of {lean}`p`, on the open set {lean}`V`
of points of the open standard simplex that the inverse chart sends into the neighbourhood of the
open simplex and $`\psi` sends into the open simplex. -/
private theorem hopfSimplexIndex_eq_fixedPointIndex_openSimplexChart :
    hopfSimplexIndex hε₀ hε g (Finset.univ.map p) = h.fixedPointIndex := by
  have := isEuclideanNeighborhoodRetract_setOf_card_support_le K q
  set e := openSimplexChart hσ
  set ψ := hopfModification hε₀ hε g
  set N := hopfSimplexNeighborhood hε₀ hε g (Finset.univ.map p)
  -- `ψ` preserves the `q`-skeleton `S` and maps `N` into it.
  let F : {x : Realization K | x.val.support.card ≤ q + 1} →
      {x : Realization K | x.val.support.card ≤ q + 1} :=
    fun x ↦ ⟨ψ x, (card_support_hopfModification_le hε₀ hε hg x).trans x.property⟩
  have hF : Continuous F := (ψ.continuous.comp continuous_subtypeVal).subtype_mk _
  let W₁ : Opens {x : Realization K | x.val.support.card ≤ q + 1} :=
    ⟨Subtype.val ⁻¹' N, N.isOpen.preimage continuous_subtypeVal⟩
  let g₁ : C(W₁, {x : Realization K | x.val.support.card ≤ q + 1}) :=
    ⟨fun a ↦ F a, hF.comp continuous_subtypeVal⟩
  -- The index of `ψ` on `N` is that of its restriction to `S`, then that of its chart reading.
  have h₁ : g₁.retractFixedPointIndex = hopfSimplexIndex hε₀ hε g (Finset.univ.map p) :=
    retractFixedPointIndex_eq_of_mapsTo (F := ψ) (fun _ ↦ rfl) le_rfl (fun x _ ↦ x.property)
      (fun x hx ↦ by
        simpa [ψ] using interior_subset ((mem_hopfSimplexNeighborhood hε₀ hε g).mp hx).1)
      (W := W₁) rfl fun _ ↦ rfl
  have h₂ : h.retractFixedPointIndex = g₁.retractFixedPointIndex := by
    refine retractFixedPointIndex_eq_of_openPartialHomeomorph (f := g₁) (F := F) (fun _ ↦ rfl)
      (e := e) (fun a ha ↦ (mem_openSimplexChart_source_iff_support_eq hσ).mpr
        ((mem_hopfSimplexNeighborhood_iff_support_eq hε₀ hε hg (congrArg Subtype.val ha) _).mp
          a.property)) ?_ fun z ↦ ?_
    · rw [hV]
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, e, mem_openSimplexChart_source, W₁, F,
        Opens.coe_mk, SetLike.mem_coe]
    · rw [hh]
      ext i
      rw [openSimplexChart_apply]
  rw [← h₁, ← h₂, retractFixedPointIndex_eq_fixedPointIndex]

omit [Finite ι] hg hV hh in
include hε hσ in
/-- The homothety factor $`1 - (q + 1) \varepsilon` of Hopf's compression on the open simplex of the
ordered {lean}`q`-simplex {lean}`p` is positive. -/
private theorem one_sub_succ_mul_pos : 0 < 1 - ((q : ℝ) + 1) * ε := by
  have := hε _ hσ
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, Nat.cast_add_one] at this
  linarith

omit [Finite ι] hg hh in
/-- On {lean}`V`, the coordinates of {lean}`g` at the vertices of {lean}`p` exceed {lean}`ε`: the
Hopf modification is positive there. -/
private theorem lt_apply_openSimplexChart_symm (z : V) (j : Fin (q + 1)) :
    ε < (g ((openSimplexChart hσ).symm z)).val (p j) :=
  (hopfCompression_apply_pos_iff hε₀ hε _ _).mp ((hV.subset z.property).2.2 j)

omit [Finite ι] hh in
/-- On {lean}`V`, where {lean}`g` takes values in the open simplex of {lean}`p` with coordinates
exceeding {lean}`ε`, the chart reading of the Hopf modification is the chart reading of {lean}`g`
followed by the homothety $`y \mapsto (y - \varepsilon) / (1 - (q + 1) \varepsilon)`. -/
private theorem hopfModification_openSimplexChart_symm_apply (z : V) (i : Fin q) :
    (hopfModification hε₀ hε g ((openSimplexChart hσ).symm z)).val (p i.succ) =
      (1 - ((q : ℝ) + 1) * ε)⁻¹ * ((g ((openSimplexChart hσ).symm z)).val (p i.succ) - ε) := by
  set x := (openSimplexChart hσ).symm z
  have hgx : (g x).val.support = Finset.univ.map p :=
    Realization.support_eq_map_of_forall_pos ((hg _).trans x.property)
      fun j ↦ hε₀.trans (lt_apply_openSimplexChart_symm hε₀ hε hσ hV z j)
  have hlt (v : ι) (hv : v ∈ Finset.univ.map p) : ε < (g x).val v := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hv
    exact lt_apply_openSimplexChart_symm hε₀ hε hσ hV z j
  rw [hopfModification_apply, hopfCompression_apply_of_support_eq hε₀ hε hgx hlt
    (Finset.mem_map_of_mem _ (Finset.mem_univ _))]
  simp [div_eq_inv_mul]

omit [Finite ι] hh in
/-- A point {lean}`x` of the closed simplex of {lean}`p`, at which {lean}`g` is at least {lean}`ε`
on the vertices of {lean}`p` and whose image under the Hopf modification $`\psi` has the coordinates
of the point at parameter {lean}`t` on the segment from the barycentre to {lean}`x`, is the inverse
chart image of a point of {lean}`V`. -/
private theorem exists_mem_openSimplexChart_symm_eq {x : Realization K}
    (hsub : x.val.support ⊆ Finset.univ.map p) (hle : ∀ j, ε ≤ (g x).val (p j))
    {t : unitInterval} (heq : ∀ i : Fin q, (hopfModification hε₀ hε g x).val (p i.succ) =
      (1 - t) * ((q : ℝ) + 1)⁻¹ + t * x.val (p i.succ)) :
    ∃ z ∈ V, ((openSimplexChart hσ).symm z : Realization K) = x := by
  set e := openSimplexChart hσ
  have hcard : (Finset.univ.map p).card = q + 1 := by simp
  -- `g x` and then `x` are supported exactly on the vertices of `p`.
  have hgx : (g x).val.support = Finset.univ.map p := Realization.support_eq_map_of_forall_pos
    ((hg x).trans ((Finset.card_le_card hsub).trans hcard.le)) fun j ↦ hε₀.trans_le (hle j)
  have hxσ : x.val.support = Finset.univ.map p :=
    Finset.eq_of_subset_of_card_le hsub (hgx ▸ hg x)
  have hxS : x.val.support.card ≤ q + 1 := hxσ ▸ hcard.le
  have hxs : (⟨x, hxS⟩ : {x : Realization K | x.val.support.card ≤ q + 1}) ∈ e.source :=
    (mem_openSimplexChart_source_iff_support_eq hσ).mpr hxσ
  -- `ψ x` lies on the segment from the barycentre to `x`, so it is in the open simplex.
  have hψ := Realization.apply_eq_of_forall_apply_succ_eq hxσ.subset
    ((support_hopfModification_subset hε₀ hε g x).trans hgx.subset) heq
  refine ⟨e ⟨x, hxS⟩, ?_, congrArg Subtype.val (e.left_inv hxs)⟩
  rw [← SetLike.mem_coe, hV]
  refine ⟨e.map_source hxs, ?_⟩
  rw [mem_ofPred_eq, e.left_inv hxs]
  refine ⟨mem_hopfSimplexNeighborhood_of_support_eq hε₀ hε hg hxσ, fun j ↦ ?_⟩
  have hxj : 0 < x.val (p j) :=
    Realization.pos_of_mem_support K x (hxσ ▸ Finset.mem_map_of_mem _ (Finset.mem_univ j))
  rw [hψ j]
  rcases (unitInterval.le_one t).lt_or_eq with ht | ht
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht) (by positivity))
      (mul_nonneg (unitInterval.nonneg t) hxj.le)
  · simpa [ht] using hxj

omit [Finite ι] in
/-- The points $`(t, z)` at which the chart reading of the Hopf modification hits the segment from
the barycentre $`c` of the open standard simplex to $`z` form a compact set. They correspond to the
points $`(t, x)` of $`[0, 1] \times |K|` with $`x` in the closed simplex of {lean}`p`,
$`(g x) v \ge \varepsilon` on its vertices and $`\psi x` on the segment from the barycentre of the
simplex to $`x`. These form a closed subset of the product of $`[0, 1]` and the compact closed
simplex of {lean}`p`, and all of them come from {lean}`V`. -/
private theorem isCompact_setOf_openSimplexChart_eq_lineMap :
    IsCompact {r : unitInterval × V |
      h r.2 = AffineMap.lineMap (fun _ ↦ ((q : ℝ) + 1)⁻¹) (r.2 : Fin q → ℝ) (r.1 : ℝ)} := by
  set e := openSimplexChart hσ
  set ψ := hopfModification hε₀ hε g
  set σ := Finset.univ.map p
  have hco (v : ι) : Continuous fun x : Realization K ↦ x.val v :=
    (continuous_apply v).comp (continuous_realization_coe K)
  have hVt (z : V) : (z : Fin q → ℝ) ∈ e.target := (hV.subset z.property).1
  let T : Set (unitInterval × Realization K) :=
    (univ ×ˢ {x | (x.val.support : Set ι) ⊆ σ}) ∩
      ((⋂ v ∈ σ, {r | ε ≤ (g r.2).val v}) ∩
        ⋂ i : Fin q, {r | (ψ r.2).val (p i.succ) =
          (1 - r.1) * ((q : ℝ) + 1)⁻¹ + r.1 * r.2.val (p i.succ)})
  have hT : IsCompact T := by
    refine (isCompact_univ.prod (isCompact_setOf_support_subset K _ σ.finite_toSet)).inter_right
      ((isClosed_biInter fun v _ ↦ isClosed_le continuous_const
        ((hco v).comp (g.continuous.comp continuous_snd))).inter
      (isClosed_iInter fun i ↦ isClosed_eq ((hco _).comp (ψ.continuous.comp continuous_snd)) ?_))
    have ht : Continuous fun r : unitInterval × Realization K ↦ (r.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub ht).mul continuous_const).add
      (ht.mul ((hco _).comp continuous_snd))
  -- `Φ (t, z) = (t, e⁻¹ z)` is an embedding of `[0, 1] × V` into `[0, 1] × |K|`, and `T` lies in
  -- its range.
  let Φ : unitInterval × V → unitInterval × Realization K := fun r ↦ (r.1, e.symm r.2)
  have hΦ : IsInducing Φ := by
    refine IsInducing.id.prodMap (IsInducing.of_comp
      (continuous_subtypeVal.comp (e.continuousOn_symm.comp_continuous continuous_subtypeVal hVt))
      (continuous_pi fun i : Fin q ↦ hco (p i.succ)) ?_)
    convert (IsInducing.subtypeVal : IsInducing ((↑) : V → Fin q → ℝ)) using 1
    exact funext fun z ↦ funext (openSimplexChart_symm_apply_succ hσ (hVt z))
  have hrange : T ⊆ range Φ := by
    rintro ⟨t, x⟩ ⟨⟨-, hsub⟩, hle, heq⟩
    simp only [mem_iInter, mem_ofPred_eq] at hle heq
    obtain ⟨z, hzV, hz⟩ := exists_mem_openSimplexChart_symm_eq hε₀ hε hg hσ hV
      (Finset.coe_subset.mp hsub) (fun j ↦ hle _ (Finset.mem_map_of_mem _ (Finset.mem_univ j)))
      heq
    exact ⟨(t, ⟨z, hzV⟩), Prod.ext rfl hz⟩
  -- The fibre of the homotopy is the preimage of `T` under `Φ`.
  convert hΦ.isCompact_preimage' hT hrange using 1
  ext ⟨t, z⟩
  have hsupp := support_openSimplexChart_symm hσ (hVt z)
  simp only [mem_ofPred_eq, mem_preimage, Φ, T, mem_inter_iff, mem_prod, mem_univ, true_and,
    mem_iInter, hh, funext_iff, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ← openSimplexChart_symm_apply_succ hσ (hVt z)]
  refine ⟨fun heq ↦ ⟨Finset.coe_subset.mpr hsupp.subset, fun v hv ↦ ?_, heq⟩, fun h ↦ h.2.2⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hv
  exact (lt_apply_openSimplexChart_symm hε₀ hε hσ hV z j).le

omit [Finite ι] hh in
/-- A point of the open standard simplex at which {lean}`g` is positive on the vertices of {lean}`p`
and the chart reading of {lean}`g` is the barycentre lies in {lean}`V`: there {lean}`g` takes the
barycentre of the simplex, whose coordinates exceed {lean}`ε`. -/
private theorem mem_of_openSimplexChart_symm_apply_eq {z : Fin q → ℝ}
    (hz : z ∈ (openSimplexChart hσ).target)
    (hpos : ∀ j, 0 < (g ((openSimplexChart hσ).symm z)).val (p j))
    (hc : ∀ i : Fin q, (g ((openSimplexChart hσ).symm z)).val (p i.succ) = ((q : ℝ) + 1)⁻¹) :
    z ∈ V := by
  set x := (openSimplexChart hσ).symm z
  have hgx : (g x).val.support = Finset.univ.map p :=
    Realization.support_eq_map_of_forall_pos ((hg _).trans x.property) hpos
  have hgj := Realization.apply_eq_of_forall_apply_succ_eq (t := 0) hgx.subset hgx.subset fun i ↦ by
    simpa using hc i
  have hs := one_sub_succ_mul_pos hε hσ
  rw [← SetLike.mem_coe, hV]
  refine ⟨hz, mem_hopfSimplexNeighborhood_of_support_eq hε₀ hε hg
    (support_openSimplexChart_symm hσ hz), fun j ↦ ?_⟩
  rw [hopfModification_apply, hopfCompression_apply_pos_iff, hgj j]
  field_simp
  linarith

omit [Finite ι] in
/-- The local degree at the barycentre of the chart reading {lean}`h` of the Hopf modification is
that of the chart reading {lean}`G` of {lean}`g`: near the points over the barycentre, {lean}`h` is
{lean}`G` followed by the homothety $`y \mapsto (y - \varepsilon) / (1 - (q + 1) \varepsilon)` of
$`\mathbb{R}^q`, which fixes the barycentre and preserves orientation. -/
private theorem localDegree_openSimplexChart_hopfModification
    (o : TauCeti.HomologicalOrientation (Fin q → ℝ) (Fin q → ℝ) q) {W : Opens (Fin q → ℝ)}
    (hW : (W : Set (Fin q → ℝ)) = (openSimplexChart hσ).target ∩
      {z | ∀ j, 0 < (g ((openSimplexChart hσ).symm z)).val (p j)})
    {G : C(W, Fin q → ℝ)}
    (hG : ∀ z : W, G z = fun i ↦ (g ((openSimplexChart hσ).symm z)).val (p i.succ)) :
    (o.comap V.isOpenEmbedding').localDegree o (Module.finrank_fin_fun ℝ) h
        (fun _ ↦ ((q : ℝ) + 1)⁻¹) =
      (o.comap W.isOpenEmbedding').localDegree o (Module.finrank_fin_fun ℝ) G
        (fun _ ↦ ((q : ℝ) + 1)⁻¹) := by
  set c : Fin q → ℝ := fun _ ↦ ((q : ℝ) + 1)⁻¹
  have hn := Module.finrank_fin_fun ℝ (n := q)
  have hVW : V ≤ W := fun z hz ↦ by
    rw [← SetLike.mem_coe, hW]
    exact ⟨(hV.subset hz).1,
      fun j ↦ hε₀.trans (lt_apply_openSimplexChart_symm hε₀ hε hσ hV ⟨z, hz⟩ j)⟩
  let incl : C(V, W) := ContinuousMap.inclusion hVW
  have hincl : IsOpenEmbedding incl := Opens.isOpenEmbedding_of_le hVW
  -- The homothety `A y = s⁻¹ • (y - ε)`, with `s = 1 - (q + 1) ε > 0`, fixes `c` and has local
  -- index `1`.
  set s : ℝ := 1 - ((q : ℝ) + 1) * ε
  have hs : 0 < s := one_sub_succ_mul_pos hε hσ
  let A : C(Fin q → ℝ, Fin q → ℝ) := ⟨fun y ↦ s⁻¹ • (y - fun _ ↦ ε), by fun_prop⟩
  have hAc : A c = c := by
    funext i
    have hs' : 1 - ((q : ℝ) + 1) * ε ≠ 0 := hs.ne'
    simp only [A, c, s, ContinuousMap.coe_mk, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
  have hA : A ⁻¹' {A c} = {c} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun hy ↦ sub_left_injective (smul_right_injective _ (inv_ne_zero hs.ne') hy),
      fun hy ↦ hy ▸ rfl⟩
  have hindex : o.localIndex o A c = 1 := by
    have hdet : (s⁻¹ • ContinuousLinearMap.id ℝ (Fin q → ℝ)).det = s⁻¹ ^ q := by
      rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one, hn]
    rw [o.localIndex_eq_sign_det hn (((hasFDerivAt_id c).sub_const _).const_smul s⁻¹)
      (by rw [hdet]; positivity), hdet, sign_pos (by positivity), SignType.coe_one]
  -- On `V`, the chart reading of `ψ` is `A ∘ G`, and every point of `W` over `c` lies in `V`.
  have hhA : h = A.comp (G.comp incl) := by
    ext z i
    rw [hh, ContinuousMap.comp_apply, ContinuousMap.comp_apply, hG]
    dsimp only
    rw [hopfModification_openSimplexChart_symm_apply hε₀ hε hg hσ hV z i]
    -- `A` acts coordinatewise, and the inclusion `V → W` does not move points.
    rfl
  have hfib : G ⁻¹' {c} ⊆ range incl := fun z hz ↦
    ⟨⟨z, mem_of_openSimplexChart_symm_apply_eq hε₀ hε hg hσ hV (hW.subset z.property).1
      (hW.subset z.property).2 fun i ↦ by simpa using congrFun ((hG z).symm.trans hz) i⟩, rfl⟩
  have hcomp := TauCeti.HomologicalOrientation.localDegree_comp_of_preimage_eq_singleton
    (o.comap V.isOpenEmbedding') o o hn hn hn (G.comp incl) hA
  rw [hAc, hindex, one_mul] at hcomp
  rw [hhA, hcomp, ← (o.comap W.isOpenEmbedding').localDegree_comap o hn hn hincl G hfib,
    TauCeti.HomologicalOrientation.comap_comap_of_comp_eq _ _ hincl V.isOpenEmbedding' rfl]

omit hV hh in
/-- *The interior index of a simplex as a local degree.* Let {lean}`g` be a skeleton-preserving
self-map of the realization of a complex on a finite vertex type, $`\psi` its Hopf modification and
{lean}`p` an ordered {lean}`q`-simplex of {lean}`K`, with vertex set
$`\sigma = \{p(0), \ldots, p(q)\}`. Read {lean}`g` in the chart of the open simplex of $`\sigma`
({name}`AbstractSimplicialComplex.openSimplexChart`), as the map
$`G(z) = (g(x)(p(1)), \ldots, g(x)(p(q)))`, $`x = e^{-1} z`, on the open set {lean}`W` of points
$`z` of the open standard simplex for which $`g(x)` has positive coordinates on $`\sigma`. Then the
fixed-point index of $`\psi` on the open simplex of $`\sigma` is $`(-1)^q` times the local degree of
{lean}`G` at the barycentre $`((q + 1)^{-1}, \ldots, (q + 1)^{-1})`, in any orientation of
$`\mathbb{R}^q`:

$`i_{\sigma}(\psi) = (-1)^q \cdot \deg_c G`.

In particular it does not depend on {lean}`ε`. -/
theorem hopfSimplexIndex_eq_neg_one_pow_mul_localDegree
    (o : TauCeti.HomologicalOrientation (Fin q → ℝ) (Fin q → ℝ) q) {W : Opens (Fin q → ℝ)}
    (hW : (W : Set (Fin q → ℝ)) = (openSimplexChart hσ).target ∩
      {z | ∀ j, 0 < (g ((openSimplexChart hσ).symm z)).val (p j)})
    {G : C(W, Fin q → ℝ)}
    (hG : ∀ z : W, G z = fun i ↦ (g ((openSimplexChart hσ).symm z)).val (p i.succ)) :
    hopfSimplexIndex hε₀ hε g (Finset.univ.map p) =
      (-1) ^ q * (o.comap W.isOpenEmbedding').localDegree o (Module.finrank_fin_fun ℝ) G
        (fun _ ↦ ((q : ℝ) + 1)⁻¹) := by
  set e := openSimplexChart hσ
  set ψ := hopfModification hε₀ hε g
  -- The open set `V` of the chart on which the chart reading `h` of `ψ` is defined.
  obtain ⟨V, hV⟩ : ∃ V : Opens (Fin q → ℝ), (V : Set (Fin q → ℝ)) = e.target ∩
      {z | (e.symm z : Realization K) ∈ hopfSimplexNeighborhood hε₀ hε g (Finset.univ.map p) ∧
        ∀ j, 0 < (ψ (e.symm z)).val (p j)} := by
    have hopen : IsOpen {x : {x : Realization K | x.val.support.card ≤ q + 1} |
        (x : Realization K) ∈ hopfSimplexNeighborhood hε₀ hε g (Finset.univ.map p) ∧
          ∀ j, 0 < (ψ x).val (p j)} := by
      simp only [ofPred_and, ofPred_forall]
      exact ((hopfSimplexNeighborhood hε₀ hε g _).isOpen.preimage continuous_subtypeVal).inter
        (isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const ((continuous_apply (p j)).comp
          ((continuous_realization_coe K).comp (ψ.continuous.comp continuous_subtypeVal))))
    exact ⟨⟨_, e.isOpen_inter_preimage_symm hopen⟩, rfl⟩
  let h : C(V, Fin q → ℝ) := ⟨fun z i ↦ (ψ (e.symm z)).val (p i.succ),
    continuous_pi fun i ↦ (continuous_apply _).comp ((continuous_realization_coe K).comp
      (ψ.continuous.comp (continuous_subtypeVal.comp (e.continuousOn_symm.comp_continuous
        continuous_subtypeVal fun z ↦ (hV.subset z.property).1))))⟩
  rw [hopfSimplexIndex_eq_fixedPointIndex_openSimplexChart hε₀ hε hg hσ hV (h := h)
      fun _ ↦ rfl,
    fixedPointIndex_eq_neg_one_pow_mul_localDegree o (Module.finrank_fin_fun ℝ) h _
      (isCompact_setOf_openSimplexChart_eq_lineMap hε₀ hε hg hσ hV fun _ ↦ rfl),
    localDegree_openSimplexChart_hopfModification hε₀ hε hg hσ hV (fun _ ↦ rfl) o hW hG]

end LocalDegree

end FixedPointIndex

end AbstractSimplicialComplex
