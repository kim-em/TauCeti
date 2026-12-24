/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.AlgebraicTopology.Cellular.Chains
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.SpectralSequence
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Homological
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.Geometry.Manifold.Morse.Projectivization.Sublevel
import scripts.DocRoles

set_option doc.verso true

/-!
# The cellular chain complex of $`\mathbb{RP}^n` and the sublevel homology of the moment function

Let $`f([x]) = \frac{\sum_j j \, x_j^2}{\sum_j x_j^2}` be the moment function with the standard
weights on $`\mathbb{RP}^n = \mathbb{P}(\mathbb{R}, \operatorname{Fin}(n + 1) \to \mathbb{R})`, and
let {forward_lean (ns := TauCeti.RealProjectiveSpace)}`X = RealProjectiveSpace n` carry the standard
CW structure {name}`TauCeti.RealProjectiveSpace.cwComplex`, with one cell in each dimension
$`0, \ldots, n`. This file compares the relative homology $`H_k(X^m, X^{m-1})` of consecutive
skeleta, which in degree $`m` is the cellular chain group {name}`TauCeti.cellularChainGroup`, with
the relative homology $`H_k(\{f \le b\}, \{f \le a\})` of a sublevel pair of $`f` across its
critical level $`m`, the value of $`f` at its critical point $`[e_m]` of index $`m`, for bounds
$`m - 1 \le a < m \le b < m + 1`.

*The skeletal pair lies in the sublevel pair.* Read in
$`\mathbb{P}(\mathbb{R}, \operatorname{Fin}(n + 1) \to \mathbb{R})` through
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization`, the skeleton
$`\operatorname{skeletonLT}(k)` is the set of lines in the span of the coordinate vectors $`e_j`
with $`j < k`
({name}`TauCeti.RealProjectiveSpace.image_homeomorphProjectivization_skeletonLT_cwComplex`), and on
such a line $`f` is at most the largest of these weights $`j`. So the $`m`-skeleton lies in
$`\{f \le m\}` and the $`(m - 1)`-skeleton in $`\{f \le m - 1\}`, and for $`m - 1 \le a \le b` with
$`m \le b` the homeomorphism is a map of pairs from the skeletal pair $`(X^m, X^{m-1})` to the
sublevel pair $`(\{f \le b\}, \{f \le a\})`
({forward}`TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap`).

*It induces isomorphisms on relative homology.* For $`m - 1 \le a < m \le b < m + 1` both of its
components are homotopy equivalences: the sublevel $`\{f \le c\}` with $`k \le c < k + 1`
deformation retracts onto the image of the $`k`-skeleton
({name}`TauCeti.exists_homotopyEquiv_skeletonLT_sublevel_projectiveMomentFunction_natCast_real`),
which applies to $`c = b` and, for $`m \ge 1`, to $`c = a`; for $`m = 0` both subspaces are empty.
By the five lemma
({name (scope := "TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance")}`TauCeti.TopPair.isIso_singularHomologyMap_of_homotopyEquiv`)
the map of pairs induces isomorphisms $`H_k(X^m, X^{m-1}; R) \cong H_k(\{f \le b\}, \{f \le a\}; R)`
in every degree $`k`
({forward}`TauCeti.RealProjectiveSpace.isIso_singularHomologyMap_projectiveMomentSkeletonPairMap`).
In degree $`m` this identifies the cellular chain group of the CW structure with the Morse relative
homology of the critical level. Being induced by a map of pairs of spaces, this identification
involves no choice of generators of the two groups. Since the bounds are independent, the sublevel
pairs at consecutive critical levels $`m` and $`m + 1` can share their middle bound.

*The cellular differentials are the Morse connecting maps.* For $`m - 1 \le a \le b \le c` with
$`m \le b` and $`m + 1 \le c`, the homeomorphism is also a map from the skeletal triple
$`(X^{m+1}, X^m, X^{m-1})` to the sublevel triple $`(\{f \le c\}, \{f \le b\}, \{f \le a\})`. The
cellular differential is the connecting map of the skeletal triple
({name}`TauCeti.cellularDifferential_eq_singularHomologyδ`), so by naturality of connecting maps
({name}`TauCeti.TopTriple.singularHomologyδ_naturality`) the two maps of pairs above carry it to the
connecting map $`H_{m+1}(\{f \le c\}, \{f \le b\}) \longrightarrow H_m(\{f \le b\}, \{f \le a\})` of
the sublevel triple
({forward (full := TauCeti.RealProjectiveSpace.cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap)}`cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap`).
These connecting maps are the first-page differentials of the spectral sequence of the filtration by
sublevels ({name}`TauCeti.filteredSpaceSpectralSequence_first_page_d_eq`). With the bounds of the
previous paragraph the maps of pairs are isomorphisms, so the incidence numbers of the CW structure
compute the Morse connecting maps: they vanish out of odd degrees for every ring of coefficients,
and over a division ring in which $`2 \ne 0` the one out of degree $`m + 1` has rank $`1` for odd
$`m < n` and $`0` otherwise. Over $`\mathbb{Q}` these ranks are the coefficients of the polynomial
$`Q` in $`\Sigma c_j t^j = \Sigma b_j t^j + (1 + t) Q(t)` for the moment function.

*The skeletal spectral sequence is the Morse spectral sequence.* Cut the levels of $`f` by a
monotone $`a : \mathbb{Z} \to \mathbb{R}` with $`k \le a k` at every $`k : \mathbb{N}` and
$`a(q) < q + 1` at every $`q : \mathbb{Z}`, so that $`\{f \le a(q)\}` contains exactly the critical
points $`[e_j]` with $`j \le q`. Then the homeomorphism maps the $`q`-skeleton into
$`\{f \le a(q)\}`, and on each step of the two filtrations it is a map of pairs as above, whose
components are homotopy equivalences. By the comparison theorem for filtered spaces
({name}`TauCeti.isIso_filteredSpaceSpectralSequenceMap`) it induces an isomorphism from the skeletal
spectral sequence of $`\mathbb{RP}^n` ({name}`TauCeti.skeletalSpectralSequence`) to the spectral
sequence of the filtration $`q \mapsto \{f \le a(q)\}` by sublevels
({forward}`TauCeti.RealProjectiveSpace.skeletalSpectralSequenceIsoProjectiveMomentFunction`), on
every page and for any coefficients. The cellular computations of the skeletal spectral sequence
({module}`TauCeti.AlgebraicTopology.Cellular.RealProjective.SpectralSequence`) therefore hold for
the Morse spectral sequence, over every ring $`R`. Its first differential from $`[e_{k+1}]` to
$`[e_k]` vanishes for even $`k` and is multiplication by $`2` in suitable coordinates for odd
$`k < n`; its second page is $`R / 2R` at $`[e_k]` for odd $`k < n` (so $`\mathbb{Z}/2` with integer
coefficients), and the $`2`-torsion of $`R` for even $`0 < k \le n`, which is zero when $`2` is not
a zero divisor. So with integer coefficients the first page
$`\mathbb{Z}, \mathbb{Z}, \ldots, \mathbb{Z}` of the moment function is not yet its second page,
which consists of the integral homology groups of $`\mathbb{RP}^n` in degrees $`0 < k < n`.

*In homological indexing.* The same homeomorphism identifies the homological spectral sequences of
the two filtrations ({name}`TauCeti.filteredSpaceHomologicalSpectralSequence`), in which
$`E^1_{p,q}` is the relative homology $`H_{p+q}(X p, X (p - 1))` of the $`p`th step
({forward}`TauCeti.RealProjectiveSpace.skeletalHomologicalSpectralSequenceIsoProjectiveMomentFunction`).
There the critical point $`[e_k]` sits at $`(k, 0)`, its filtration index being its position among
the critical levels. Every page lives on the row $`q = 0`, so every differential $`d_r` with
$`r \ge 2` changes the row and vanishes: the homological Morse spectral sequence of $`\mathbb{RP}^n`
degenerates at $`E^2`, with coefficients in any abelian category with coproducts. Over a ring $`R`,
$`E^1_{k,0}` is $`R` for $`k \le n`, the differential $`d^1 : E^1_{k+1,0} \longrightarrow E^1_{k,0}`
is $`0` for even $`k` and, in suitable coordinates, multiplication by $`2` for odd $`k` with
$`k + 1 \le n`, and $`E^2_{k,0}` is $`R` for $`k = 0`, $`R / 2R` for odd $`k < n` and the
$`2`-torsion of $`R` for even $`0 < k \le n`.

## Main results

All in the namespace {name}`TauCeti.RealProjectiveSpace`:

* {forward (full := TauCeti.RealProjectiveSpace.projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT)}`projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT`:
  the skeleton $`\operatorname{skeletonLT}(k)` of $`\mathbb{RP}^n` lies in the sublevel
  $`\{f \le c\}` when every $`j < k` has $`j \le c`.
* {forward (full := TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap)}`projectiveMomentSkeletonPairMap`:
  the skeletal pair $`(X^m, X^{m-1})` maps into the sublevel pair $`(\{f \le b\}, \{f \le a\})` for
  $`m - 1 \le a \le b` with $`m \le b`.
* {forward (full := TauCeti.RealProjectiveSpace.isIso_singularHomologyMap_projectiveMomentSkeletonPairMap)}`isIso_singularHomologyMap_projectiveMomentSkeletonPairMap`:
  for $`m - 1 \le a < m \le b < m + 1` this map induces isomorphisms on relative singular homology
  in every degree.
* {forward (full := TauCeti.RealProjectiveSpace.cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap)}`cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap`:
  these maps carry the cellular differential to the connecting map of the sublevel triple.
* {forward (full := TauCeti.RealProjectiveSpace.singularHomologyδ_projectiveMomentFunction_eq_zero_of_even)}`singularHomologyδ_projectiveMomentFunction_eq_zero_of_even`:
  the connecting map
  $`H_{m+1}(\{f \le c\}, \{f \le b\}) \longrightarrow H_m(\{f \le b\}, \{f \le a\})` vanishes for
  even $`m`, over every ring.
* {forward (full := TauCeti.RealProjectiveSpace.finrank_range_singularHomologyδ_projectiveMomentFunction_of_two_ne_zero)}`finrank_range_singularHomologyδ_projectiveMomentFunction_of_two_ne_zero`:
  over a division ring in which $`2 \ne 0`, it has rank $`1` for odd $`m < n` and $`0` otherwise.
* {forward (full := TauCeti.RealProjectiveSpace.mapsTo_homeomorphProjectivization_preimageSkeleton)}`mapsTo_homeomorphProjectivization_preimageSkeleton`
  and
  {forward (full := TauCeti.RealProjectiveSpace.skeletalSpectralSequenceIsoProjectiveMomentFunction)}`skeletalSpectralSequenceIsoProjectiveMomentFunction`:
  the $`q`-skeleton lies in $`\{f \le a(q)\}`, and the skeletal spectral sequence of
  $`\mathbb{RP}^n` is isomorphic to the spectral sequence of the filtration
  $`q \mapsto \{f \le a(q)\}` by sublevels.
* {forward (full := TauCeti.RealProjectiveSpace.filteredSpaceSpectralSequence_page_two_d_projectiveMomentFunction_eq_zero_of_even)}`filteredSpaceSpectralSequence_page_two_d_projectiveMomentFunction_eq_zero_of_even`
  and
  {forward (full := TauCeti.RealProjectiveSpace.exists_linearEquiv_filteredSpaceSpectralSequence_page_two_d_projectiveMomentFunction_eq_two_mul)}`exists_linearEquiv_filteredSpaceSpectralSequence_page_two_d_projectiveMomentFunction_eq_two_mul`:
  the first differentials of the sublevel spectral sequence are $`0` into even indices and $`2` into
  odd ones.
* {forward (full := TauCeti.RealProjectiveSpace.nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_odd)}`nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_odd`,
  {forward (full := TauCeti.RealProjectiveSpace.nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_zmod)}`nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_zmod`,
  {forward (full := TauCeti.RealProjectiveSpace.nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_even)}`nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_even`
  and
  {forward (full := TauCeti.RealProjectiveSpace.isZero_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_even)}`isZero_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_even`:
  its second page is $`R / 2R` ($`\mathbb{Z}/2` over $`\mathbb{Z}`) at odd indices $`k < n` and the
  $`2`-torsion of $`R` at even indices $`0 < k \le n`.
* {forward (full := TauCeti.RealProjectiveSpace.skeletalHomologicalSpectralSequenceIsoProjectiveMomentFunction)}`skeletalHomologicalSpectralSequenceIsoProjectiveMomentFunction`:
  the same isomorphism of spectral sequences in homological indexing.
* {forward (full := TauCeti.RealProjectiveSpace.isZero_filteredSpaceHomologicalSpectralSequence_page_X_projectiveMomentFunction)}`isZero_filteredSpaceHomologicalSpectralSequence_page_X_projectiveMomentFunction`
  and
  {forward (full := TauCeti.RealProjectiveSpace.degeneratesAt_two_filteredSpaceHomologicalSpectralSequence_projectiveMomentFunction)}`degeneratesAt_two_filteredSpaceHomologicalSpectralSequence_projectiveMomentFunction`:
  the homological sublevel spectral sequence lives on the row $`q = 0` and degenerates at $`E^2`.
* {forward (full := TauCeti.RealProjectiveSpace.nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_projectiveMomentFunction)}`nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_projectiveMomentFunction`,
  {forward (full := TauCeti.RealProjectiveSpace.filteredSpaceHomologicalSpectralSequence_page_one_d_projectiveMomentFunction_eq_zero_of_even)}`filteredSpaceHomologicalSpectralSequence_page_one_d_projectiveMomentFunction_eq_zero_of_even`
  and
  {forward (full := TauCeti.RealProjectiveSpace.exists_filteredSpaceHomologicalSpectralSequence_page_one_d_projectiveMomentFunction_eq_two_mul)}`exists_filteredSpaceHomologicalSpectralSequence_page_one_d_projectiveMomentFunction_eq_two_mul`:
  its first page is $`R` at each critical point, with differentials $`0` out of $`(k + 1, 0)` for
  even $`k` and $`2` for odd $`k < n`.
* {forward (full := TauCeti.RealProjectiveSpace.nonempty_filteredSpaceHomologicalSpectralSequence_page_two_X_zero_projectiveMomentFunction)}`nonempty_filteredSpaceHomologicalSpectralSequence_page_two_X_zero_projectiveMomentFunction`,
  {forward (full := TauCeti.RealProjectiveSpace.nonempty_filteredSpaceHomologicalSpectralSequence_page_two_X_projectiveMomentFunction_of_odd)}`nonempty_filteredSpaceHomologicalSpectralSequence_page_two_X_projectiveMomentFunction_of_odd`,
  {forward (full := TauCeti.RealProjectiveSpace.nonempty_filteredSpaceHomologicalSpectralSequence_page_two_X_projectiveMomentFunction_zmod)}`nonempty_filteredSpaceHomologicalSpectralSequence_page_two_X_projectiveMomentFunction_zmod`,
  {forward (full := TauCeti.RealProjectiveSpace.nonempty_filteredSpaceHomologicalSpectralSequence_page_two_X_projectiveMomentFunction_of_even)}`nonempty_filteredSpaceHomologicalSpectralSequence_page_two_X_projectiveMomentFunction_of_even`
  and
  {forward (full := TauCeti.RealProjectiveSpace.isZero_filteredSpaceHomologicalSpectralSequence_page_two_X_projectiveMomentFunction_of_even)}`isZero_filteredSpaceHomologicalSpectralSequence_page_two_X_projectiveMomentFunction_of_even`:
  its second page is $`R` at $`(0, 0)`, $`R / 2R` ($`\mathbb{Z}/2` over $`\mathbb{Z}`) at $`(k, 0)`
  for odd $`k < n`, and the $`2`-torsion of $`R` at $`(k, 0)` for even $`0 < k \le n`.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and Remark 3.3.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 0.4 (the cell structure of $`\mathbb{RP}^n`) and Section 2.2 (cellular homology).
* J. McCleary, _A User's Guide to Spectral Sequences_, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 (the spectral sequence of a filtered complex) and Chapter 3 (the comparison of
  spectral sequences).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex Projectivization
open scoped ContinuousMap LinearAlgebra.Projectivization

universe u v

namespace TauCeti.RealProjectiveSpace

attribute [local instance] cwComplex

variable {n : ℕ}

/-- *The skeleta of $`\mathbb{RP}^n` lie in sublevels of the moment function.* If every $`j < k`
satisfies $`j \le c`, the moment function $`f` with the standard weights is at most {lean}`c` on the
image in {lean}`ℙ ℝ (Fin (n + 1) → ℝ)` of the skeleton $`\operatorname{skeletonLT}(k)` of the
standard CW structure: that image is the set of lines spanned by the coordinate vectors $`e_j` with
$`j < k`. -/
theorem projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT {c : ℝ} {k : ℕ}
    (hc : ∀ j : ℕ, j < k → (j : ℝ) ≤ c) {x : RealProjectiveSpace n}
    (hx : x ∈ (skeletonLT (univ : Set (RealProjectiveSpace n)) (k : ℕ∞) :
      Set (RealProjectiveSpace n))) :
    projectiveMomentFunction ℝ (fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
      (homeomorphProjectivization n x) ≤ c := by
  have hx' := mem_image_of_mem (homeomorphProjectivization n) hx
  rw [image_homeomorphProjectivization_skeletonLT_cwComplex, SetLike.mem_coe,
    Submodule.mem_projectivization_iff_submodule_le] at hx'
  refine projectiveMomentFunction_le_of_mem_projectivization ?_
  rw [Submodule.mem_projectivization_iff_submodule_le]
  exact hx'.trans (Submodule.span_mono (image_mono fun j hj ↦ hc j hj))

/-- *The skeletal pair of $`\mathbb{RP}^n` in the sublevel pair.* For $`m - 1 \le a \le b` with
$`m \le b`, the homeomorphism {name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization` as a
map of pairs from the skeletal pair $`(X^m, X^{m-1})` of the standard CW structure on
$`\mathbb{RP}^n` to the sublevel pair $`(\{f \le b\}, \{f \le a\})` of the moment function with the
standard weights: the {lean}`m`-skeleton lies in $`\{f \le m\}` and the $`(m - 1)`-skeleton in
$`\{f \le m - 1\}`, by
{name}`projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT`. -/
def projectiveMomentSkeletonPairMap (m : ℕ) {a b : ℝ} (ha : (m : ℝ) - 1 ≤ a) (hb : (m : ℝ) ≤ b)
    (hab : a ≤ b) :
    skeletonPair (univ : Set (RealProjectiveSpace n)) m ⟶
      sublevelPair (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) hab :=
  TopPair.ofInclusionMap _ _
    { toFun x := ⟨homeomorphProjectivization n x,
        projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT
          (fun j hj ↦ by
            have : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hj
            linarith) x.property⟩
      continuous_toFun := ((homeomorphProjectivization n).continuous.comp
        continuous_subtypeVal).subtype_mk _ }
    fun x hx ↦ projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT
      (fun j hj ↦ by
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
        linarith) hx

/-- On the ambient spaces, {name}`TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap` is
the homeomorphism {name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization`. Not
{attr}`@[simp]`: its left side is not in simp normal form, since {tactic}`simp` rewrites the subtype
of the target inside {name}`Subtype.val` ({name}`Set.mem_ofPred_eq`) and the skeleton inside the
source ({name}`SetLike.coe_sort_coe`). -/
theorem coe_projectiveMomentSkeletonPairMap_fst_apply (m : ℕ) {a b : ℝ} (ha : (m : ℝ) - 1 ≤ a)
    (hb : (m : ℝ) ≤ b) (hab : a ≤ b)
    (x : skeletonLT (univ : Set (RealProjectiveSpace n)) ((m + 1 : ℕ) : ℕ∞)) :
    (TopPair.Hom.fst (projectiveMomentSkeletonPairMap m ha hb hab) x).val =
      homeomorphProjectivization n x := by
  simp only [projectiveMomentSkeletonPairMap, TopPair.ofInclusionMap_fst_apply,
    ContinuousMap.coe_mk]

/-- On the subspaces, {name}`TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap` is the
homeomorphism {name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization`. Not {attr}`@[simp]`,
for the same reason as
{name}`TauCeti.RealProjectiveSpace.coe_projectiveMomentSkeletonPairMap_fst_apply`. -/
theorem coe_projectiveMomentSkeletonPairMap_snd_apply (m : ℕ) {a b : ℝ} (ha : (m : ℝ) - 1 ≤ a)
    (hb : (m : ℝ) ≤ b) (hab : a ≤ b)
    (x : skeletonLT (univ : Set (RealProjectiveSpace n)) (m : ℕ∞)) :
    (TopPair.Hom.snd (projectiveMomentSkeletonPairMap m ha hb hab) x).val =
      homeomorphProjectivization n x := by
  simp only [projectiveMomentSkeletonPairMap, TopPair.ofInclusionMap_snd_apply,
    ContinuousMap.coe_mk]

/-- The $`(m - 1)`-skeleton of $`\mathbb{RP}^n` is homotopy equivalent to the sublevel
$`\{f \le c\}` through the homeomorphism
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization`, for $`m - 1 \le c < m`. For $`m = 0`
both are empty, for every $`c < 0`. -/
private theorem exists_homotopyEquiv_skeletonLT_sublevel_sub (m : ℕ) {c : ℝ}
    (hc : 0 < m → (m : ℝ) - 1 ≤ c) (hcm : c < m) :
    ∃ e : (skeletonLT (univ : Set (RealProjectiveSpace n)) (m : ℕ∞) :
          Set (RealProjectiveSpace n)) ≃ₕ
        {x : ℙ ℝ (Fin (n + 1) → ℝ) |
          projectiveMomentFunction ℝ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c},
      ∀ x, (e x : ℙ ℝ (Fin (n + 1) → ℝ)) = homeomorphProjectivization n x := by
  cases m with
  | zero =>
    have : IsEmpty (skeletonLT (univ : Set (RealProjectiveSpace n)) ((0 : ℕ) : ℕ∞) :
        Set (RealProjectiveSpace n)) := by
      rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty]
      infer_instance
    have : IsEmpty {x : ℙ ℝ (Fin (n + 1) → ℝ) |
        projectiveMomentFunction ℝ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c} :=
      ⟨fun x ↦ by
        have := le_projectiveMomentFunction (𝕜 := ℝ) (w := fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
          (c := 0) (fun i ↦ Nat.cast_nonneg _) x
        have := x.property
        simp only [mem_ofPred_eq] at this
        push_cast at hcm
        linarith⟩
    exact ⟨Homeomorph.empty.toHomotopyEquiv, isEmptyElim⟩
  | succ m =>
    exact exists_homotopyEquiv_skeletonLT_sublevel_projectiveMomentFunction_natCast_real
      (by have := hc m.succ_pos; push_cast at this; linarith) (by exact_mod_cast hcm)

/-- *The cellular chains of $`\mathbb{RP}^n` are the Morse relative homology of the moment
function.* For $`m - 1 \le a < m \le b < m + 1`, the map of pairs
{name}`TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap` induced by the homeomorphism
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization`, from the skeletal pair
$`(X^m, X^{m-1})` of the standard CW structure on $`\mathbb{RP}^n` to the sublevel pair
$`(\{f \le b\}, \{f \le a\})` of the moment function, induces isomorphisms on relative singular
homology in every degree {lean}`k`, with coefficients in any abelian category with coproducts. In
degree {lean}`m` the source is the cellular chain group {name}`TauCeti.cellularChainGroup`. -/
theorem isIso_singularHomologyMap_projectiveMomentSkeletonPairMap (m : ℕ) {a b : ℝ}
    (ha : (m : ℝ) - 1 ≤ a) (ham : a < m) (hb : (m : ℝ) ≤ b) (hbm : b < m + 1) {A : Type u}
    [Category.{v} A] [Abelian A] [HasCoproducts.{0} A] (R : A) (k : ℕ) :
    IsIso ((skeletonPair (univ : Set (RealProjectiveSpace n)) m).singularHomologyMap
      (projectiveMomentSkeletonPairMap m ha hb (ham.le.trans hb)) R k) := by
  obtain ⟨e₁, he₁⟩ :=
    exists_homotopyEquiv_skeletonLT_sublevel_projectiveMomentFunction_natCast_real (n := n)
      (c := b) (m := m) hb hbm
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_skeletonLT_sublevel_sub (n := n) m (fun _ ↦ ha) ham
  refine TopPair.isIso_singularHomologyMap_of_homotopyEquiv _ e₁ e₂ ?_ ?_ R k
  · ext x : 2
    exact Subtype.ext ((coe_projectiveMomentSkeletonPairMap_fst_apply m ha hb _ x).trans
      (he₁ x).symm)
  · ext x : 2
    exact Subtype.ext ((coe_projectiveMomentSkeletonPairMap_snd_apply m ha hb _ x).trans
      (he₂ x).symm)

/-! ### The cellular differentials are the Morse connecting maps -/

/-- The skeletal triple $`(X^{m+1}, X^m, X^{m-1})` of $`\mathbb{RP}^n` maps into the sublevel triple
$`(\{f \le c\}, \{f \le b\}, \{f \le a\})` by
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization`, for $`m - 1 \le a \le b \le c` with
$`m \le b` and $`m + 1 \le c`. Its inner and outer pair maps are
{name}`TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap` at {lean}`m` and $`m + 1`. -/
private def projectiveMomentSkeletonTripleMap (m : ℕ) {a b c : ℝ} (ha : (m : ℝ) - 1 ≤ a)
    (hb : (m : ℝ) ≤ b) (hc : (m : ℝ) + 1 ≤ c) (hab : a ≤ b) (hbc : b ≤ c) :
    skeletonTriple (univ : Set (RealProjectiveSpace n)) m ⟶
      TopTriple.ofInclusions (X := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) hab)
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) hbc) :=
  TopTriple.homMk (TopPair.Hom.snd (projectiveMomentSkeletonPairMap m ha hb hab))
    (TopPair.Hom.fst (projectiveMomentSkeletonPairMap m ha hb hab))
    (TopPair.Hom.fst (projectiveMomentSkeletonPairMap (m + 1) (by push_cast; linarith)
      (by push_cast; linarith) hbc))
    (by
      ext x
      exact Subtype.ext ((coe_projectiveMomentSkeletonPairMap_fst_apply m ha hb hab _).trans
        (coe_projectiveMomentSkeletonPairMap_snd_apply m ha hb hab x).symm))
    (by
      ext x
      exact Subtype.ext ((coe_projectiveMomentSkeletonPairMap_fst_apply (m + 1) _ _ hbc _).trans
        (coe_projectiveMomentSkeletonPairMap_fst_apply m ha hb hab x).symm))

/-- *The cellular differential of $`\mathbb{RP}^n` is the Morse connecting map of the moment
function.* For $`m - 1 \le a \le b \le c` with $`m \le b` and $`m + 1 \le c`, the maps of pairs
{name}`TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap` at {lean}`m` and $`m + 1` carry
the cellular differential $`H_{m+1}(X^{m+1}, X^m) \longrightarrow H_m(X^m, X^{m-1})` of the standard
CW structure to the connecting map
$`H_{m+1}(\{f \le c\}, \{f \le b\}) \longrightarrow H_m(\{f \le b\}, \{f \le a\})` of the sublevel
triple of the moment function, with coefficients in any abelian category with coproducts. For
$`m - 1 \le a < m \le b < m + 1 \le c < m + 2` the two maps of pairs induce isomorphisms
({name}`TauCeti.RealProjectiveSpace.isIso_singularHomologyMap_projectiveMomentSkeletonPairMap`), so
the connecting maps of the sublevel triples, the first-page differentials of the Morse spectral
sequence, are the cellular differentials. -/
@[reassoc]
theorem cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap (m : ℕ)
    {a b c : ℝ} (ha : (m : ℝ) - 1 ≤ a) (hb : (m : ℝ) ≤ b) (hc : (m : ℝ) + 1 ≤ c) (hab : a ≤ b)
    (hbc : b ≤ c) {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{0} A] (R : A) :
    cellularDifferential (univ : Set (RealProjectiveSpace n)) R m ≫
        TopPair.singularHomologyMap (projectiveMomentSkeletonPairMap m ha hb hab) R m =
      TopPair.singularHomologyMap (projectiveMomentSkeletonPairMap (m + 1)
          (by push_cast; linarith) (by push_cast; linarith) hbc) R (m + 1) ≫
        (TopTriple.ofInclusions (X := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) hab)
          (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
            hbc)).singularHomologyδ R (m + 1) m := by
  have h := TopTriple.singularHomologyδ_naturality
    (projectiveMomentSkeletonTripleMap (n := n) m ha hb hc hab hbc) R (m + 1) m
  rwa [TopPair.hom_ext_of_fst
      (f := TopTriple.innerPair.map (projectiveMomentSkeletonTripleMap m ha hb hc hab hbc))
      (g := projectiveMomentSkeletonPairMap m ha hb hab)
      ((TopTriple.innerPair_map_fst _).trans (TopTriple.homSnd_homMk ..)),
    TopPair.hom_ext_of_fst
      (f := TopTriple.outerPair.map (projectiveMomentSkeletonTripleMap m ha hb hc hab hbc))
      (g := projectiveMomentSkeletonPairMap (m + 1) (by push_cast; linarith)
        (by push_cast; linarith) hbc)
      ((TopTriple.outerPair_map_fst _).trans (TopTriple.homFst_homMk ..)),
    ← cellularDifferential_eq_singularHomologyδ] at h

/-- *The Morse connecting maps of $`\mathbb{RP}^n` out of odd degrees vanish.* For even {lean}`m`
and bounds $`m - 1 \le a \le b` with $`m \le b < m + 1 \le c < m + 2`, the connecting map
$`H_{m+1}(\{f \le c\}, \{f \le b\}; R) \longrightarrow H_m(\{f \le b\}, \{f \le a\}; R)` of the
sublevel triple of the moment function vanishes, for every ring {lean}`R`. -/
theorem singularHomologyδ_projectiveMomentFunction_eq_zero_of_even (R : Type) [Ring R] {m : ℕ}
    (hm : Even m) {a b c : ℝ} (ha : (m : ℝ) - 1 ≤ a) (hb : (m : ℝ) ≤ b) (hbm : b < m + 1)
    (hc : (m : ℝ) + 1 ≤ c) (hcm : c < m + 2) (hab : a ≤ b) :
    (TopTriple.ofInclusions (X := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) hab)
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
          (hbm.le.trans hc))).singularHomologyδ (ModuleCat.of R R) (m + 1) m = 0 := by
  have := isIso_singularHomologyMap_projectiveMomentSkeletonPairMap (n := n) (m + 1) (a := b)
    (b := c) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (ModuleCat.of R R) (m + 1)
  have key := cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap
    (n := n) m ha hb hc hab (hbm.le.trans hc) (ModuleCat.of R R)
  rw [(cellularDifferential_eq_zero_iff _ R m).2 fun c c' ↦
    cellularIncidence_cwComplex_eq_zero_of_even R hm c c', zero_comp] at key
  exact (cancel_epi _).1 (key.symm.trans comp_zero.symm)

/-- *Ranks of the Morse connecting maps of $`\mathbb{RP}^n` away from characteristic two.* If
$`2 \ne 0` in the division ring {lean}`F`, then for bounds
$`m - 1 \le a < m \le b < m + 1 \le c < m + 2`, the connecting map
$`H_{m+1}(\{f \le c\}, \{f \le b\}; F) \longrightarrow H_m(\{f \le b\}, \{f \le a\}; F)` of the
sublevel triple of the moment function has rank $`1` for odd $`m < n` and rank $`0` otherwise, as
the cellular differential of the standard CW structure does
({name}`TauCeti.RealProjectiveSpace.finrank_range_cellularChainComplex_d_of_two_ne_zero`). Over
$`\mathbb{Q}` on $`\mathbb{RP}^2` the critical counts are $`1, 1, 1`, the Betti numbers $`1, 0, 0`,
and the connecting maps out of degrees $`1` and $`2` have ranks $`0` and $`1`. -/
theorem finrank_range_singularHomologyδ_projectiveMomentFunction_of_two_ne_zero {F : Type}
    [DivisionRing F] (h2 : (2 : F) ≠ 0) (m : ℕ) {a b c : ℝ} (ha : (m : ℝ) - 1 ≤ a) (ham : a < m)
    (hb : (m : ℝ) ≤ b) (hbm : b < m + 1) (hc : (m : ℝ) + 1 ≤ c) (hcm : c < m + 2) :
    Module.finrank F (LinearMap.range ((TopTriple.ofInclusions
        (X := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
          (ham.le.trans hb))
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
          (hbm.le.trans hc))).singularHomologyδ (ModuleCat.of F F) (m + 1) m).hom) =
      if Odd m ∧ m < n then 1 else 0 := by
  have := isIso_singularHomologyMap_projectiveMomentSkeletonPairMap (n := n) m ha ham hb hbm
    (ModuleCat.of F F) m
  have := isIso_singularHomologyMap_projectiveMomentSkeletonPairMap (n := n) (m + 1) (a := b)
    (b := c) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (ModuleCat.of F F) (m + 1)
  rw [ModuleCat.finrank_range_hom_eq_of_comp_eq
    (cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap (n := n) m ha hb
      hc (ham.le.trans hb) (hbm.le.trans hc) (ModuleCat.of F F)).symm,
    ← finrank_range_cellularChainComplex_d_of_two_ne_zero h2]
  -- The differential of the cellular chain complex is the cellular differential, up to the
  -- identifications `TauCeti.cellularChainComplex_X` of its objects with the cellular chain groups.
  refine (ModuleCat.finrank_range_hom_eq_of_comp_eq
    (e₁ := eqToHom (cellularChainComplex_X univ (ModuleCat.of F F) (m + 1)).symm)
    (e₂ := eqToHom (cellularChainComplex_X univ (ModuleCat.of F F) m).symm) ?_).symm
  simp only [cellularChainComplex_d, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]


/-! ### The skeletal spectral sequence is the sublevel spectral sequence -/

section SpectralSequence

variable {a : ℤ → ℝ}

/-- The stage {lean}`q` of the skeletal filtration of $`\mathbb{RP}^n`, the {lean}`q`-skeleton, is
homotopy equivalent to the sublevel $`\{f \le c\}` through the homeomorphism
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization`, for $`q \le c < q + 1`. For $`q < 0`
both are empty, for every $`c < q + 1`. -/
private theorem exists_homotopyEquiv_preimageSkeleton_sublevel {q : ℤ} {c : ℝ}
    (hqc : 0 ≤ q → (q : ℝ) ≤ c) (hcq : c < q + 1) :
    ∃ e : preimageSkeleton (univ : Set (RealProjectiveSpace n))
          (id : TopCat.of (RealProjectiveSpace n) → RealProjectiveSpace n) q ≃ₕ
        {x : ℙ ℝ (Fin (n + 1) → ℝ) |
          projectiveMomentFunction ℝ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c},
      ∀ x, (e x : ℙ ℝ (Fin (n + 1) → ℝ)) = homeomorphProjectivization n x := by
  have hq : (q : ℝ) + 1 ≤ ((q + 1).toNat : ℕ) := by exact_mod_cast Int.self_le_toNat (q + 1)
  obtain ⟨e, he⟩ := exists_homotopyEquiv_skeletonLT_sublevel_sub (n := n) (q + 1).toNat (c := c)
    (fun h ↦ by
      have h₀ : (0 : ℤ) < q + 1 := by exact_mod_cast Int.lt_toNat.1 h
      have h' : (((q + 1).toNat : ℕ) : ℝ) = q + 1 := by
        exact_mod_cast Int.toNat_of_nonneg h₀.le
      linarith [hqc (by lia)])
    (by linarith)
  exact ⟨(Homeomorph.setCongr ((preimageSkeleton_def _ _).trans
    Set.preimage_id)).toHomotopyEquiv.trans e, fun x ↦ he _⟩

/-- *The skeleta of $`\mathbb{RP}^n` lie in the sublevels of a cut.* For a monotone
$`a : \mathbb{Z} \to \mathbb{R}` with $`k \le a k` at every $`k : \mathbb{N}`, the homeomorphism
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization` carries the stage {lean}`q` of the
skeletal filtration of $`\mathbb{RP}^n`, the {lean}`q`-skeleton, into the sublevel $`\{f \le a(q)\}`
of the moment function $`f` with the standard weights. -/
theorem mapsTo_homeomorphProjectivization_preimageSkeleton (ha : Monotone a)
    (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) (q : ℤ) :
    MapsTo (TopCat.ofHom (homeomorphProjectivization n).toContinuousMap :
        TopCat.of (RealProjectiveSpace n) ⟶ TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
      (preimageSkeleton (univ : Set (RealProjectiveSpace n))
        (id : TopCat.of (RealProjectiveSpace n) → RealProjectiveSpace n) q)
      {x | projectiveMomentFunction ℝ (fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) x ≤ a q} :=
  fun x hx ↦ projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT
    (k := (q + 1).toNat) (fun j hj ↦ (hle j).trans (ha (by have := Int.lt_toNat.1 hj; lia)))
    (by rwa [preimageSkeleton_def] at hx)

/-- On every step $`i \le j` of the two filtrations, the map of pairs from the skeletal pair
$`(X^j, X^i)` of $`\mathbb{RP}^n` to the sublevel pair $`(\{f \le a(j)\}, \{f \le a(i)\})` induced
by the homeomorphism {name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization` induces
isomorphisms on relative singular homology: both of its components are homotopy equivalences. -/
private theorem isIso_singularHomologyMap_filteredSpaceStepMap_homeomorphProjectivization
    (ha : Monotone a) (hlt : ∀ q : ℤ, a q < q + 1) (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) {A : Type u}
    [Category.{v} A] [Abelian A] [HasCoproducts.{0} A] (R : A) {i j : ℤ} (hij : i ≤ j) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (filteredSpaceStepMap
      (monotone_preimageSkeleton (C := (univ : Set (RealProjectiveSpace n)))
        (id : TopCat.of (RealProjectiveSpace n) → RealProjectiveSpace n))
      ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp ha)
      _ (mapsTo_homeomorphProjectivization_preimageSkeleton ha hle) hij) R k) := by
  have hqc (q : ℤ) (hq : 0 ≤ q) : (q : ℝ) ≤ a q := by
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    exact_mod_cast hle j
  obtain ⟨e₁, he₁⟩ := exists_homotopyEquiv_preimageSkeleton_sublevel (n := n) (hqc j) (hlt j)
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_preimageSkeleton_sublevel (n := n) (hqc i) (hlt i)
  refine TopPair.isIso_singularHomologyMap_of_homotopyEquiv _ e₁ e₂ ?_ ?_ R k
  · ext x : 2
    exact Subtype.ext ((filteredSpaceStepMap_fst_apply ..).trans (he₁ x).symm)
  · ext x : 2
    exact Subtype.ext ((filteredSpaceStepMap_snd_apply ..).trans (he₂ x).symm)

/-- The morphism of spectral sequences induced by the homeomorphism
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization`, from the skeletal filtration of
$`\mathbb{RP}^n` to the filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the moment function,
is an isomorphism: on every step it is a map of pairs whose two components are homotopy
equivalences. -/
private theorem isIso_filteredSpaceSpectralSequenceMap_homeomorphProjectivization
    (ha : Monotone a) (hlt : ∀ q : ℤ, a q < q + 1) (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) {A : Type u}
    [Category.{v} A] [Abelian A] [HasCoproducts.{0} A] (R : A) :
    IsIso (filteredSpaceSpectralSequenceMap R
      (monotone_preimageSkeleton (C := (univ : Set (RealProjectiveSpace n)))
        (id : TopCat.of (RealProjectiveSpace n) → RealProjectiveSpace n))
      ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp ha)
      _ (mapsTo_homeomorphProjectivization_preimageSkeleton ha hle)) :=
  isIso_filteredSpaceSpectralSequenceMap R _ _ _ _ fun _ k ↦
    isIso_singularHomologyMap_filteredSpaceStepMap_homeomorphProjectivization ha hlt hle R _ k

/-- *The skeletal and the sublevel spectral sequences of $`\mathbb{RP}^n` agree.* Let
$`a : \mathbb{Z} \to \mathbb{R}` be a monotone cut with $`k \le a k` at every $`k : \mathbb{N}` and
$`a(q) < q + 1` at every $`q : \mathbb{Z}`, so that the sublevel $`\{f \le a(q)\}` of the moment
function $`f` contains the critical points $`[e_j]` with $`j \le q` and no other. The homeomorphism
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization` carries the $`q`-skeleton of the
standard CW structure into $`\{f \le a(q)\}`
({name}`TauCeti.RealProjectiveSpace.mapsTo_homeomorphProjectivization_preimageSkeleton`), and it
induces an isomorphism from the skeletal spectral sequence of $`\mathbb{RP}^n`
({name}`TauCeti.skeletalSpectralSequence`) to the spectral sequence of the filtration
$`q \mapsto \{f \le a(q)\}` by sublevels, with coefficients in any abelian category with coproducts.
On every page the cell of dimension $`k` and the critical point $`[e_k]`, of index $`k`, both sit at
$`(1 - 2k, k - 1)` ({name}`TauCeti.skeletalLineEmbedding`). -/
def skeletalSpectralSequenceIsoProjectiveMomentFunction (ha : Monotone a)
    (hlt : ∀ q : ℤ, a q < q + 1) (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) {A : Type u} [Category.{v} A]
    [Abelian A] [HasCoproducts.{0} A] (R : A) :
    skeletalSpectralSequence (RealProjectiveSpace n) R ≅
      filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) R
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha) :=
  @asIso _ _ _ _ _
    (isIso_filteredSpaceSpectralSequenceMap_homeomorphProjectivization ha hlt hle R)

/-- The isomorphism
{name}`TauCeti.RealProjectiveSpace.skeletalSpectralSequenceIsoProjectiveMomentFunction` is the
morphism of spectral sequences induced by the homeomorphism
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization`. -/
@[simp]
lemma skeletalSpectralSequenceIsoProjectiveMomentFunction_hom (ha : Monotone a)
    (hlt : ∀ q : ℤ, a q < q + 1) (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) {A : Type u} [Category.{v} A]
    [Abelian A] [HasCoproducts.{0} A] (R : A) :
    (skeletalSpectralSequenceIsoProjectiveMomentFunction ha hlt hle R).hom =
      filteredSpaceSpectralSequenceMap R
        (monotone_preimageSkeleton (C := (univ : Set (RealProjectiveSpace n)))
          (id : TopCat.of (RealProjectiveSpace n) → RealProjectiveSpace n))
        ((sublevel_mono _).comp ha) _
        (mapsTo_homeomorphProjectivization_preimageSkeleton ha hle) := by
  simp only [skeletalSpectralSequenceIsoProjectiveMomentFunction, asIso_hom]

/-! ### The first two pages of the sublevel spectral sequence -/

section Ring

variable (R : Type) [Ring R] (ha : Monotone a) (hlt : ∀ q : ℤ, a q < q + 1)
  (hle : ∀ k : ℕ, (k : ℝ) ≤ a k)

include hlt hle

/-- The objects of the {lean}`r`th pages of the skeletal spectral sequence of $`\mathbb{RP}^n` and
of the sublevel spectral sequence of the moment function, identified by
{name}`TauCeti.RealProjectiveSpace.skeletalSpectralSequenceIsoProjectiveMomentFunction`. -/
private def pageXIso (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    ((skeletalSpectralSequence (RealProjectiveSpace n) (ModuleCat.of R R)).page r).X pq ≅
      ((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) (ModuleCat.of R R)
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha)).page r).X pq :=
  HomologicalComplex.Hom.isoApp ((SpectralSequence.pageFunctor _ _ _ r hr).mapIso
    (skeletalSpectralSequenceIsoProjectiveMomentFunction ha hlt hle (ModuleCat.of R R))) pq

/-- The identification {name}`pageXIso` commutes with the differentials of the two pages. -/
private lemma pageXIso_hom_comp_d (r : ℤ) (hr : 2 ≤ r) (i j : ℤ × ℤ) :
    (pageXIso R ha hlt hle r hr i).hom ≫
        ((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) (ModuleCat.of R R)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page r).d i j =
      ((skeletalSpectralSequence (RealProjectiveSpace n) (ModuleCat.of R R)).page r).d i j ≫
        (pageXIso R ha hlt hle r hr j).hom :=
  ((skeletalSpectralSequenceIsoProjectiveMomentFunction ha hlt hle
    (ModuleCat.of R R)).hom.hom r hr).comm i j

/-- *The first differentials of the moment function on $`\mathbb{RP}^n` vanish into even indices.*
For even {lean}`k`, the differential of the first page of the spectral sequence of the filtration
$`q \mapsto \{f \le a(q)\}` by sublevels of the moment function, from the critical point
$`[e_{k+1}]` to the critical point $`[e_k]`, is zero, for every ring {lean}`R`. -/
theorem filteredSpaceSpectralSequence_page_two_d_projectiveMomentFunction_eq_zero_of_even
    {k : ℕ} (hk : Even k) :
    ((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) (ModuleCat.of R R)
      ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
        ha)).page 2).d
      (skeletalLineEmbedding.f (k + 1)) (skeletalLineEmbedding.f k) = 0 := by
  rw [← cancel_epi (pageXIso R ha hlt hle 2 le_rfl _).hom, pageXIso_hom_comp_d,
    skeletalSpectralSequence_page_two_d_eq_zero_of_even R hk, zero_comp, comp_zero]

/-- *The first differentials of the moment function on $`\mathbb{RP}^n` into odd indices are $`2`.*
For odd {lean}`k` with $`k + 1 \le n`, the objects of the first page of the spectral sequence of the
filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the moment function at the critical points
$`[e_{k+1}]` and $`[e_k]` are both {lean}`R`, in coordinates in which the differential between them
is multiplication by $`2`, for every ring {lean}`R`. -/
theorem
    exists_linearEquiv_filteredSpaceSpectralSequence_page_two_d_projectiveMomentFunction_eq_two_mul
    {k : ℕ} (hk : Odd k) (hkn : k + 1 ≤ n) :
    ∃ (φ : ((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (ModuleCat.of R R)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page 2).X
          (skeletalLineEmbedding.f (k + 1)) ≃ₗ[R] R)
      (ψ : ((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (ModuleCat.of R R)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page 2).X
          (skeletalLineEmbedding.f k) ≃ₗ[R] R), ∀ x,
      ψ (((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) (ModuleCat.of R R)
            ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
              ha)).page 2).d
          (skeletalLineEmbedding.f (k + 1)) (skeletalLineEmbedding.f k) x) = 2 * φ x := by
  obtain ⟨φ, ψ, h⟩ := exists_linearEquiv_skeletalSpectralSequence_page_two_d_eq_two_mul R hk hkn
  refine ⟨(pageXIso R ha hlt hle 2 le_rfl _).symm.toLinearEquiv ≪≫ₗ φ,
    (pageXIso R ha hlt hle 2 le_rfl _).symm.toLinearEquiv ≪≫ₗ ψ, fun x ↦ ?_⟩
  -- Evaluating `pageXIso_hom_comp_d` at the preimage of `x` expresses the sublevel differential
  -- through the skeletal one, which `h` computes.
  have hx := congr($(pageXIso_hom_comp_d (n := n) R ha hlt hle 2 le_rfl
    (skeletalLineEmbedding.f (k + 1)) (skeletalLineEmbedding.f k))
      ((pageXIso R ha hlt hle 2 le_rfl (skeletalLineEmbedding.f (k + 1))).inv x))
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hx
  simp [hx, h]

/-- *The second page of the moment function on $`\mathbb{RP}^n` at odd indices.* For odd $`k < n`,
the object at the critical point $`[e_k]` on the page after the first of the spectral sequence of
the filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the moment function is $`R / 2R`,
although on the first page it is {lean}`R`. -/
theorem nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_odd
    {k : ℕ} (hk : Odd k) (hkn : k < n) :
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (ModuleCat.of R R)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page 3).X
        (skeletalLineEmbedding.f k) ≃ₗ[R] R ⧸ R ∙ (2 : R)) :=
  ⟨(pageXIso R ha hlt hle 3 (by lia) _).symm.toLinearEquiv ≪≫ₗ
    skeletalSpectralSequencePageThreeXLinearEquivOfOdd R hk hkn⟩

/-- *The second page of the moment function on $`\mathbb{RP}^n` at even indices.* For even {lean}`k`
with $`0 < k \le n`, the object at the critical point $`[e_k]` on the page after the first of the
spectral sequence of the filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the moment function
is the $`2`-torsion {lean}`{r : R | r * 2 = 0}` of {lean}`R`, although on the first page it is
{lean}`R`.
-/
theorem nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_even
    {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) (hkn : k ≤ n) :
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (ModuleCat.of R R)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page 3).X
        (skeletalLineEmbedding.f k) ≃ₗ[R] LinearMap.ker (LinearMap.toSpanSingleton R R 2)) :=
  ⟨(pageXIso R ha hlt hle 3 (by lia) _).symm.toLinearEquiv ≪≫ₗ
    skeletalSpectralSequencePageThreeXLinearEquivOfEven R hk hk0 hkn⟩

/-- *The second page of the moment function on $`\mathbb{RP}^n` vanishes at even indices.* If right
multiplication by $`2` is injective on {lean}`R`, then for even $`k > 0` the object at the critical
point $`[e_k]` on the page after the first of the spectral sequence of the filtration
$`q \mapsto \{f \le a(q)\}` by sublevels of the moment function is zero, although on the first page
it is {lean}`R` for $`k \le n`. -/
theorem isZero_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_even
    (h2 : IsRightRegular (2 : R)) {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) :
    IsZero (((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (ModuleCat.of R R)
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha)).page 3).X
      (skeletalLineEmbedding.f k)) :=
  (isZero_skeletalSpectralSequence_page_three_X_of_even R h2 hk hk0).of_iso
    (pageXIso R ha hlt hle 3 (by lia) _).symm

end Ring

/-- *The integral second page of the moment function on $`\mathbb{RP}^n` at odd indices.* For odd
$`k < n`, the object at the critical point $`[e_k]` on the page after the first of the spectral
sequence of the filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the moment function, with
integer coefficients, is $`\mathbb{Z}/2`, although on the first page it is $`\mathbb{Z}`. -/
theorem nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_zmod
    (ha : Monotone a) (hlt : ∀ q : ℤ, a q < q + 1) (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) {k : ℕ}
    (hk : Odd k) (hkn : k < n) :
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (ModuleCat.of ℤ ℤ)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page 3).X
        (skeletalLineEmbedding.f k) ≃ₗ[ℤ] ZMod 2) :=
  ⟨(pageXIso ℤ ha hlt hle 3 (by lia) _).symm.toLinearEquiv ≪≫ₗ
    skeletalSpectralSequencePageThreeXIntLinearEquivOfOdd hk hkn⟩

/-! ### The homological indexing

In the homological spectral sequence of a filtration $`X`
({name}`TauCeti.filteredSpaceHomologicalSpectralSequence`), the object $`E^1_{p,q}` is
$`H_{p+q}(X p, X (p - 1))`. For the filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the
moment function, the critical point $`[e_k]` lies in the step
$`(\{f \le a(k)\}, \{f \le a(k - 1)\})`, so it sits at $`(k, 0)`. Its object on page $`r` is the
object at $`(1 - 2k, k - 1)` on page $`r + 1` of {name}`TauCeti.filteredSpaceSpectralSequence`. -/

/-- *The skeletal and the sublevel spectral sequences of $`\mathbb{RP}^n` agree, in homological
indexing.* Let $`a : \mathbb{Z} \to \mathbb{R}` be a monotone cut with $`k \le a k` at every
$`k : \mathbb{N}` and $`a(q) < q + 1` at every $`q : \mathbb{Z}`. The homeomorphism
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization` induces an isomorphism from the
homological spectral sequence of the skeletal filtration of $`\mathbb{RP}^n` to the homological
spectral sequence of the filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the moment function,
with coefficients in any abelian category with coproducts. On the first page the cell of dimension
$`k` and the critical point $`[e_k]`, of index $`k`, both sit at $`(k, 0)`. -/
def skeletalHomologicalSpectralSequenceIsoProjectiveMomentFunction (ha : Monotone a)
    (hlt : ∀ q : ℤ, a q < q + 1) (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) {A : Type u} [Category.{v} A]
    [Abelian A] [HasCoproducts.{0} A] (R : A) :
    filteredSpaceHomologicalSpectralSequence R
        (monotone_preimageSkeleton (C := (univ : Set (RealProjectiveSpace n)))
          (id : TopCat.of (RealProjectiveSpace n) → RealProjectiveSpace n)) ≅
      filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) R
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha) :=
  @asIso _ _ _ _ _ (isIso_filteredSpaceHomologicalSpectralSequenceMap R _ _ _
    (mapsTo_homeomorphProjectivization_preimageSkeleton ha hle) fun _ k ↦
      isIso_singularHomologyMap_filteredSpaceStepMap_homeomorphProjectivization ha hlt hle R _ k)

/-- The isomorphism
{name}`TauCeti.RealProjectiveSpace.skeletalHomologicalSpectralSequenceIsoProjectiveMomentFunction`
is the morphism of homological spectral sequences induced by the homeomorphism
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization`. -/
@[simp]
lemma skeletalHomologicalSpectralSequenceIsoProjectiveMomentFunction_hom (ha : Monotone a)
    (hlt : ∀ q : ℤ, a q < q + 1) (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) {A : Type u} [Category.{v} A]
    [Abelian A] [HasCoproducts.{0} A] (R : A) :
    (skeletalHomologicalSpectralSequenceIsoProjectiveMomentFunction ha hlt hle R).hom =
      filteredSpaceHomologicalSpectralSequenceMap R
        (monotone_preimageSkeleton (C := (univ : Set (RealProjectiveSpace n)))
          (id : TopCat.of (RealProjectiveSpace n) → RealProjectiveSpace n))
        ((sublevel_mono _).comp ha) _
        (mapsTo_homeomorphProjectivization_preimageSkeleton ha hle) := by
  simp only [skeletalHomologicalSpectralSequenceIsoProjectiveMomentFunction, asIso_hom]

section HomologicalPage

variable {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{0} A] (R : A)
  (ha : Monotone a) (hlt : ∀ q : ℤ, a q < q + 1) (hle : ∀ k : ℕ, (k : ℝ) ≤ a k)

/-- The object at $`(p, q)` on page {lean}`r` of the homological spectral sequence of the sublevels
of the moment function is the object at $`(1 - 2p - q, p - 1)` on page $`r + 1` of the skeletal
spectral sequence of $`\mathbb{RP}^n`. -/
private def homologicalPageXIso (r r' : ℤ) (hr : 1 ≤ r) (hr' : r + 1 = r') (p q : ℤ)
    (pq' : ℤ × ℤ) (hpq' : pq' = (1 - 2 * p - q, p - 1)) :
    ((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) R
      ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
        ha)).page r).X (p, q) ≅
      ((skeletalSpectralSequence (RealProjectiveSpace n) R).page r' (by lia)).X pq' :=
  HomologicalComplex.Hom.isoApp ((SpectralSequence.pageFunctor _ _ _ r hr).mapIso
    (skeletalHomologicalSpectralSequenceIsoProjectiveMomentFunction ha hlt hle R).symm) (p, q) ≪≫
    CochainComplex.homologicalFiltrationSpectralSequencePageXIso _ _ r r' hr hr' p q pq'.1 pq'.2
      (by rw [hpq']) (by rw [hpq'])

/-- The identification {name}`homologicalPageXIso` commutes with the differentials of the two pages.
-/
private lemma homologicalPageXIso_hom_comp_d (r r' : ℤ) (hr : 1 ≤ r) (hr' : r + 1 = r')
    (p q : ℤ) (pq' : ℤ × ℤ) (hpq' : pq' = (1 - 2 * p - q, p - 1)) (p₁ q₁ : ℤ) (pq₁' : ℤ × ℤ)
    (hpq₁' : pq₁' = (1 - 2 * p₁ - q₁, p₁ - 1)) :
    (homologicalPageXIso R ha hlt hle r r' hr hr' p q pq' hpq').hom ≫
        ((skeletalSpectralSequence (RealProjectiveSpace n) R).page r' (by lia)).d pq' pq₁' =
      ((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) R
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha)).page r).d (p, q) (p₁, q₁) ≫
        (homologicalPageXIso R ha hlt hle r r' hr hr' p₁ q₁ pq₁' hpq₁').hom := by
  subst hpq' hpq₁'
  rw [homologicalPageXIso, homologicalPageXIso, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    CochainComplex.homologicalFiltrationSpectralSequencePageXIso_hom_d,
    HomologicalComplex.Hom.isoApp_hom, HomologicalComplex.Hom.isoApp_hom]
  -- The page of `TauCeti.filteredSpaceHomologicalSpectralSequence` is, by its `abbrev`, the page
  -- of `CochainComplex.homologicalFiltrationSpectralSequence` appearing on the left.
  exact HomologicalComplex.Hom.comm_assoc _ _ _ _

include hlt hle in
/-- *The homological sublevel spectral sequence of $`\mathbb{RP}^n` lives on one row.* On every page
$`r \ge 1` of the homological spectral sequence of the filtration $`q \mapsto \{f \le a(q)\}` by
sublevels of the moment function, the object at $`(p, q)` vanishes for $`q \ne 0`. On the first page
it is the relative homology $`H_{p+q}(\{f \le a(p)\}, \{f \le a(p - 1)\})`, which is concentrated in
degree {lean}`p`. -/
theorem isZero_filteredSpaceHomologicalSpectralSequence_page_X_projectiveMomentFunction
    (r : ℤ) (hr : 1 ≤ r) (p : ℤ) {q : ℤ} (hq : q ≠ 0) :
    IsZero (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) R
      ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
        ha)).page r).X (p, q)) :=
  have := finite_cwComplex (n := n)
  have (m : ℕ) : Finite (cell (univ : Set (RealProjectiveSpace n)) m) :=
    RelCWComplex.FiniteType.finite_cell m
  have := Abelian.hasFiniteBiproducts (C := A)
  SpectralSequence.isZero_page_X_of_le _ le_rfl
    ((isZero_skeletalSpectralSequence_page_two_X R _ fun k hk ↦ hq (by
        simp only [skeletalLineEmbedding_f, Prod.mk.injEq] at hk
        lia)).of_iso (homologicalPageXIso R ha hlt hle 1 2 le_rfl rfl p q _ rfl)) r hr

include hlt hle in
/-- *The homological sublevel spectral sequence of $`\mathbb{RP}^n` degenerates at the second page.*
Every differential $`d_r : E^r_{p,q} \longrightarrow E^r_{p-r,q+r-1}` with $`r \ge 2` of the
homological spectral sequence of the filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the
moment function vanishes, with coefficients in any abelian category with coproducts: it changes the
row by $`r - 1 \ne 0`, and every page lives on the row $`q = 0`. Only the first differential, from
$`[e_{k+1}]` to $`[e_k]`, can be nonzero. -/
theorem degeneratesAt_two_filteredSpaceHomologicalSpectralSequence_projectiveMomentFunction :
    (filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) R
      ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
        ha)).DegeneratesAt 2 :=
  SpectralSequence.degeneratesAt_two_of_oneRow _ (by lia) 0 fun pq hq ↦
    isZero_filteredSpaceHomologicalSpectralSequence_page_X_projectiveMomentFunction R ha hlt hle 1
      le_rfl pq.1 hq

end HomologicalPage

section HomologicalRing

variable (R : Type) [Ring R] (ha : Monotone a) (hlt : ∀ q : ℤ, a q < q + 1)
  (hle : ∀ k : ℕ, (k : ℝ) ≤ a k)

include hlt hle

/-- *The homological first page of the moment function on $`\mathbb{RP}^n`.* For $`k \le n`, the
object $`E^1_{k,0} = H_k(\{f \le a(k)\}, \{f \le a(k - 1)\})` at the critical point $`[e_k]` of the
homological spectral sequence of the filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the
moment function is {lean}`R`, for every ring {lean}`R`. -/
theorem nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_projectiveMomentFunction
    {k : ℕ} (hk : k ≤ n) :
    Nonempty (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (ModuleCat.of R R)
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha)).page 1).X (k, 0) ≃ₗ[R] R) :=
  ⟨(homologicalPageXIso (ModuleCat.of R R) ha hlt hle 1 2 le_rfl rfl k 0 _
    (by simp)).toLinearEquiv ≪≫ₗ skeletalSpectralSequenceFirstPageLinearEquiv R hk⟩

/-- *The homological first differentials of the moment function on $`\mathbb{RP}^n` into even
indices vanish.* For even {lean}`k`, the differential $`d^1 : E^1_{k+1,0} \longrightarrow E^1_{k,0}`
of the homological spectral sequence of the filtration $`q \mapsto \{f \le a(q)\}` by sublevels of
the moment function, from the critical point $`[e_{k+1}]` to the critical point $`[e_k]`, is zero,
for every ring {lean}`R`. -/
theorem filteredSpaceHomologicalSpectralSequence_page_one_d_projectiveMomentFunction_eq_zero_of_even
    {k : ℕ} (hk : Even k) :
    ((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
      (ModuleCat.of R R)
      ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
        ha)).page 1).d (k + 1, 0) (k, 0) = 0 := by
  rw [← cancel_mono (homologicalPageXIso (ModuleCat.of R R) ha hlt hle 1 2 le_rfl rfl k 0
      (skeletalLineEmbedding.f k) (by simp)).hom, zero_comp,
    ← homologicalPageXIso_hom_comp_d (ModuleCat.of R R) ha hlt hle 1 2 le_rfl rfl _ _
      (skeletalLineEmbedding.f (k + 1)) (by simp),
    skeletalSpectralSequence_page_two_d_eq_zero_of_even R hk, comp_zero]

/-- *The homological first differentials of the moment function on $`\mathbb{RP}^n` into odd indices
are $`2`.* For odd {lean}`k` with $`k + 1 \le n`, the objects $`E^1_{k+1,0}` and $`E^1_{k,0}` at the
critical points $`[e_{k+1}]` and $`[e_k]` of the homological spectral sequence of the filtration
$`q \mapsto \{f \le a(q)\}` by sublevels of the moment function are both {lean}`R`, in coordinates
in which the differential $`d^1` between them is multiplication by $`2`, for every ring {lean}`R`.
-/
theorem
    exists_filteredSpaceHomologicalSpectralSequence_page_one_d_projectiveMomentFunction_eq_two_mul
    {k : ℕ} (hk : Odd k) (hkn : k + 1 ≤ n) :
    ∃ (φ : ((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (ModuleCat.of R R)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page 1).X (k + 1, 0) ≃ₗ[R] R)
      (ψ : ((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (ModuleCat.of R R)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page 1).X (k, 0) ≃ₗ[R] R), ∀ x,
      ψ (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (ModuleCat.of R R)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page 1).d (k + 1, 0) (k, 0) x) = 2 * φ x := by
  obtain ⟨φ, ψ, h⟩ := exists_linearEquiv_skeletalSpectralSequence_page_two_d_eq_two_mul R hk hkn
  have hk₁ : skeletalLineEmbedding.f (k + 1) = (1 - 2 * ((k : ℤ) + 1) - 0, (k : ℤ) + 1 - 1) := by
    simp
  refine ⟨(homologicalPageXIso (ModuleCat.of R R) ha hlt hle 1 2 le_rfl rfl _ _ _
      hk₁).toLinearEquiv ≪≫ₗ φ,
    (homologicalPageXIso (ModuleCat.of R R) ha hlt hle 1 2 le_rfl rfl k 0 _
      (by simp)).toLinearEquiv ≪≫ₗ ψ, fun x ↦ ?_⟩
  -- Evaluating `homologicalPageXIso_hom_comp_d` at `x` expresses the sublevel differential
  -- through the skeletal one, which `h` computes.
  have hx := congr($(homologicalPageXIso_hom_comp_d (ModuleCat.of R R) ha hlt hle 1 2 le_rfl rfl _ _
    _ hk₁ k 0 (skeletalLineEmbedding.f k) (by simp)) x)
  simp only [ConcreteCategory.comp_apply] at hx
  simp [← hx, h]

/-- *The homological second page of the moment function on $`\mathbb{RP}^n` at the minimum.* The
object $`E^2_{0,0}` at the critical point $`[e_0]` of the homological spectral sequence of the
filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the moment function is {lean}`R`. -/
theorem nonempty_filteredSpaceHomologicalSpectralSequence_page_two_X_zero_projectiveMomentFunction :
    Nonempty (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (ModuleCat.of R R)
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha)).page 2).X (0, 0) ≃ₗ[R] R) :=
  ⟨(homologicalPageXIso (ModuleCat.of R R) ha hlt hle 2 3 (by lia) rfl 0 0 _
    (by simp)).toLinearEquiv ≪≫ₗ skeletalSpectralSequencePageThreeXZeroLinearEquiv R⟩

/-- *The homological second page of the moment function on $`\mathbb{RP}^n` at odd indices.* For odd
$`k < n`, the object $`E^2_{k,0}` at the critical point $`[e_k]` of the homological spectral
sequence of the filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the moment function is
$`R / 2R`, although $`E^1_{k,0}` is {lean}`R`. -/
theorem nonempty_filteredSpaceHomologicalSpectralSequence_page_two_X_projectiveMomentFunction_of_odd
    {k : ℕ} (hk : Odd k) (hkn : k < n) :
    Nonempty (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (ModuleCat.of R R)
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha)).page 2).X (k, 0) ≃ₗ[R] R ⧸ R ∙ (2 : R)) :=
  ⟨(homologicalPageXIso (ModuleCat.of R R) ha hlt hle 2 3 (by lia) rfl k 0 _
    (by simp)).toLinearEquiv ≪≫ₗ skeletalSpectralSequencePageThreeXLinearEquivOfOdd R hk hkn⟩

/-- *The homological second page of the moment function on $`\mathbb{RP}^n` at even indices.* For
even {lean}`k` with $`0 < k \le n`, the object $`E^2_{k,0}` at the critical point $`[e_k]` of the
homological spectral sequence of the filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the
moment function is the $`2`-torsion {lean}`{r : R | r * 2 = 0}` of {lean}`R`, although $`E^1_{k,0}`
is {lean}`R`. -/
theorem
    nonempty_filteredSpaceHomologicalSpectralSequence_page_two_X_projectiveMomentFunction_of_even
    {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) (hkn : k ≤ n) :
    Nonempty (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (ModuleCat.of R R)
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha)).page 2).X (k, 0) ≃ₗ[R] LinearMap.ker (LinearMap.toSpanSingleton R R 2)) :=
  ⟨(homologicalPageXIso (ModuleCat.of R R) ha hlt hle 2 3 (by lia) rfl k 0 _
    (by simp)).toLinearEquiv ≪≫ₗ skeletalSpectralSequencePageThreeXLinearEquivOfEven R hk hk0 hkn⟩

/-- *The homological second page of the moment function on $`\mathbb{RP}^n` vanishes at even
indices.* If right multiplication by $`2` is injective on {lean}`R`, then for even $`k > 0` the
object $`E^2_{k,0}` at the critical point $`[e_k]` of the homological spectral sequence of the
filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the moment function is zero, although
$`E^1_{k,0}` is {lean}`R` for $`k \le n`. -/
theorem isZero_filteredSpaceHomologicalSpectralSequence_page_two_X_projectiveMomentFunction_of_even
    (h2 : IsRightRegular (2 : R)) {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) :
    IsZero (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (ModuleCat.of R R)
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha)).page 2).X (k, 0)) :=
  (isZero_skeletalSpectralSequence_page_three_X_of_even R h2 hk hk0).of_iso
    (homologicalPageXIso (ModuleCat.of R R) ha hlt hle 2 3 (by lia) rfl k 0 _ (by simp))

end HomologicalRing

/-- *The integral homological second page of the moment function on $`\mathbb{RP}^n` at odd
indices.* For odd $`k < n`, the object $`E^2_{k,0}` at the critical point $`[e_k]` of the
homological spectral sequence of the filtration $`q \mapsto \{f \le a(q)\}` by sublevels of the
moment function, with integer coefficients, is $`\mathbb{Z}/2`, although $`E^1_{k,0}` is
$`\mathbb{Z}`. -/
theorem nonempty_filteredSpaceHomologicalSpectralSequence_page_two_X_projectiveMomentFunction_zmod
    (ha : Monotone a) (hlt : ∀ q : ℤ, a q < q + 1) (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) {k : ℕ}
    (hk : Odd k) (hkn : k < n) :
    Nonempty (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (ModuleCat.of ℤ ℤ)
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha)).page 2).X (k, 0) ≃ₗ[ℤ] ZMod 2) :=
  ⟨(homologicalPageXIso (ModuleCat.of ℤ ℤ) ha hlt hle 2 3 (by lia) rfl k 0 _
    (by simp)).toLinearEquiv ≪≫ₗ skeletalSpectralSequencePageThreeXIntLinearEquivOfOdd hk hkn⟩

end SpectralSequence

end TauCeti.RealProjectiveSpace
