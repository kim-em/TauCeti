/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.JordanBrouwer
public import TauCeti.Geometry.Manifold.LocallyFlat.Separation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.Circle.Schoenflies
import TauCeti.Topology.ConnectedComponents
import scripts.DocRoles

set_option doc.verso true

/-!
# The complementary domains of a bicollared sphere

Let $`\sigma : S^{m-1} \to S^m` be a continuous injection of the unit sphere of a finite-dimensional
real normed space $`E` into the unit sphere of a real normed space $`F` of dimension $`\dim E + 1`,
and write $`\Sigma` for its image. By the Jordan–Brouwer separation theorem
({name}`TauCeti.natCard_connectedComponents_sphere_compl_range_eq_two`), $`S^m \setminus \Sigma` has
exactly two connected components. This file describes these components in the situation of M.
Brown's generalized Schoenflies theorem, where $`\sigma` has a bicollar
$`b : S^{m-1} \times \mathbb{R} \to S^m` ({name}`TauCeti.IsBicollar`).

* For any exterior point $`y \notin \Sigma`, $`S^m \setminus \Sigma` splits into the component of
  $`y` and a disjoint second component
  ({forward}`TauCeti.exists_connectedComponentIn_compl_range_sphere_eq_union`). If a continuous
  function $`\varphi` on $`S^m` vanishes exactly on $`\Sigma` and takes both signs, then the two
  components are $`\{\varphi > 0\}` and $`\{\varphi < 0\}`
  ({forward}`TauCeti.connectedComponentIn_compl_range_eq_setOf_pos` and
  {forward}`TauCeti.connectedComponentIn_compl_range_eq_setOf_neg`). These statements need no
  bicollar and hold in every dimension.
* For $`m \ge 2`, the positive side $`b (S^{m-1} \times (0, \infty))` of the bicollar lies in one
  component and the negative side $`b (S^{m-1} \times (-\infty, 0))` in the other
  ({forward}`TauCeti.IsBicollar.disjoint_connectedComponentIn_compl_range`). These components are
  open and path connected ({forward}`TauCeti.IsBicollar.exists_connectedComponentIn_eq`). That each
  side lies in a single component holds for any bicollar of a preconnected space
  ({name}`TauCeti.IsBicollar.image_subset_connectedComponentIn`).
* In every dimension $`m \ge 0`, the closure of each component $`U` is $`U \cup \Sigma`, and its
  frontier is $`\Sigma` ({forward}`TauCeti.IsBicollar.closure_connectedComponentIn_compl_range` and
  {forward}`TauCeti.IsBicollar.frontier_connectedComponentIn_compl_range`). In particular, for
  $`\varphi` as above, the closure of $`\{\varphi > 0\}` is $`\{\varphi \ge 0\}`
  ({forward}`TauCeti.IsBicollar.closure_setOf_pos` and
  {forward}`TauCeti.IsBicollar.closure_setOf_neg`).

Brown proves his theorem with a continuous surjection $`g : S^m \to S^m` which is a latitude map on
the collar and collapses the two pieces outside it to the poles $`p` and $`-p`
({name (scope := "TauCeti.Topology.Schoenflies.Collapse")}`TauCeti.IsBicollar.exists_collapse`).
Then $`\varphi(y) = \langle g(y), p\rangle` vanishes exactly on $`\Sigma` and takes both signs. So
the closures of the two complementary domains of $`\Sigma` are the preimages under $`g` of the two
closed hemispheres, $`\{0 \le \langle g(y), p\rangle\}` and $`\{\langle g(y), p\rangle \le 0\}`, and
their common frontier $`\Sigma` is the preimage of the equator. The two outer pieces are cellular,
and collapsing them identifies each preimage with a closed hemisphere; this is Brown's theorem
({name (scope := "TauCeti.Topology.Schoenflies.Disc")}`TauCeti.IsBicollar.exists_homeomorph_closure_connectedComponentIn_compl_range`).

The hypothesis $`m \ge 2` in {forward}`TauCeti.IsBicollar.exists_connectedComponentIn_eq` and
{forward}`TauCeti.IsBicollar.disjoint_connectedComponentIn_compl_range` makes $`S^{m-1}` connected,
so that each side of the bicollar is connected. For $`m = 1` the two sides of the bicollar of two
points of the circle need not lie in different components.

## References

* M. Brown, _A proof of the generalized Schoenflies theorem_, Bull. Amer. Math. Soc. 66 (1960),
  74–76, Theorem 5 and its proof.
-/

public section

namespace TauCeti

open Function Metric Module Set Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {σ : sphere (0 : E) 1 → sphere (0 : F) 1}

section Function

/-- *The two complementary components of an embedded sphere.* For a continuous injection
$`\sigma : S(E) \to S(F)` with
$`\operatorname{finrank}(\mathbb{R}, F) = \operatorname{finrank}(\mathbb{R}, E) + 1` and a point
{lean}`y ∉ range σ`, there is a point {forward_lean}`w ∉ range σ` in the opposite complementary
component: the components of {lean}`y` and $`w` in {lean}`(range σ)ᶜ` are disjoint and cover
{lean}`(range σ)ᶜ`. -/
theorem exists_connectedComponentIn_compl_range_sphere_eq_union
    (hEF : finrank ℝ F = finrank ℝ E + 1) (hc : Continuous σ) (hi : Injective σ)
    {y : sphere (0 : F) 1} (hy : y ∉ range σ) :
    ∃ w ∉ range σ,
      Disjoint (connectedComponentIn (range σ)ᶜ y) (connectedComponentIn (range σ)ᶜ w) ∧
      (range σ)ᶜ = connectedComponentIn (range σ)ᶜ y ∪ connectedComponentIn (range σ)ᶜ w := by
  have hcard := natCard_connectedComponents_sphere_compl_range_eq_two hEF hc hi
  obtain ⟨c, hcne, hcall⟩ :=
    (Nat.card_eq_two_iff' ((⟨y, hy⟩ : ↥(range σ)ᶜ) : ConnectedComponents ↥(range σ)ᶜ)).1 hcard
  obtain ⟨⟨w, hw⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  refine ⟨w, hw, disjoint_left.2 fun z hzy hzw ↦ hcne ?_, ?_⟩
  · rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq]
    exact (connectedComponentIn_eq hzw).trans (connectedComponentIn_eq hzy).symm
  · refine Subset.antisymm (fun z hz ↦ ?_)
      (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
    by_cases hzy :
        ((⟨z, hz⟩ : ↥(range σ)ᶜ) : ConnectedComponents ↥(range σ)ᶜ) =
          ((⟨y, hy⟩ : ↥(range σ)ᶜ) : ConnectedComponents ↥(range σ)ᶜ)
    · rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq] at hzy
      exact Or.inl (hzy ▸ mem_connectedComponentIn hz)
    · have hzw := hcall _ hzy
      rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq] at hzw
      exact Or.inr (hzw ▸ mem_connectedComponentIn hz)

variable {φ : sphere (0 : F) 1 → ℝ}

/-- *The positive domain of a function vanishing exactly on an embedded sphere.* Let {lean}`σ` be a
continuous injection of the unit sphere of a real normed space {lean}`E` into the unit sphere of a
real normed space of dimension $`\dim E + 1`, and let {lean}`φ` be a continuous function vanishing
exactly on the image of {lean}`σ` and taking a negative value. Then the set where {lean}`φ` is
positive is the connected component of each of its points in the complement of that image. -/
theorem connectedComponentIn_compl_range_eq_setOf_pos (hEF : finrank ℝ F = finrank ℝ E + 1)
    (hc : Continuous σ) (hi : Injective σ) (hφ : Continuous φ)
    (hφσ : ∀ y, φ y = 0 ↔ y ∈ range σ) {z : sphere (0 : F) 1} (hz : φ z < 0)
    {y : sphere (0 : F) 1} (hy : 0 < φ y) :
    connectedComponentIn (range σ)ᶜ y = {w | 0 < φ w} :=
  connectedComponentIn_eq_of_natCard_eq_two
    (natCard_connectedComponents_sphere_compl_range_eq_two hEF hc hi)
    (isOpen_lt continuous_const hφ) (isOpen_lt hφ continuous_const)
    (Ioi_disjoint_Iio_same.preimage φ)
    (show φ ⁻¹' Ioi 0 ∪ φ ⁻¹' Iio 0 = _ by
      rw [← preimage_union, union_comm, Iio_union_Ioi, preimage_compl,
        (Set.ext hφσ : φ ⁻¹' {0} = range σ)])
    ⟨z, hz⟩ hy

/-- *The negative domain of a function vanishing exactly on an embedded sphere.* Let {lean}`σ` be a
continuous injection of the unit sphere of a real normed space {lean}`E` into the unit sphere of a
real normed space of dimension $`\dim E + 1`, and let {lean}`φ` be a continuous function vanishing
exactly on the image of {lean}`σ` and taking a positive value. Then the set where {lean}`φ` is
negative is the connected component of each of its points in the complement of that image. -/
theorem connectedComponentIn_compl_range_eq_setOf_neg (hEF : finrank ℝ F = finrank ℝ E + 1)
    (hc : Continuous σ) (hi : Injective σ) (hφ : Continuous φ)
    (hφσ : ∀ y, φ y = 0 ↔ y ∈ range σ) {z : sphere (0 : F) 1} (hz : 0 < φ z)
    {y : sphere (0 : F) 1} (hy : φ y < 0) :
    connectedComponentIn (range σ)ᶜ y = {w | φ w < 0} :=
  connectedComponentIn_eq_of_natCard_eq_two
    (natCard_connectedComponents_sphere_compl_range_eq_two hEF hc hi)
    (isOpen_lt hφ continuous_const) (isOpen_lt continuous_const hφ)
    (Ioi_disjoint_Iio_same.preimage φ).symm
    (show φ ⁻¹' Iio 0 ∪ φ ⁻¹' Ioi 0 = _ by
      rw [← preimage_union, Iio_union_Ioi, preimage_compl,
        (Set.ext hφσ : φ ⁻¹' {0} = range σ)])
    ⟨z, hz⟩ hy

end Function

namespace IsBicollar

variable {b : sphere (0 : E) 1 × ℝ → sphere (0 : F) 1}

/-- The two sides of a bicollar of a sphere $`S^{m-1}` in $`S^m`, $`m \ge 2`, lie in two disjoint
open path-connected sets covering the complement of its image, which are the two connected
components of that complement. -/
theorem exists_connectedComponentIn_eq (hb : IsBicollar σ b)
    (hEF : finrank ℝ F = finrank ℝ E + 1) (hE : 1 < finrank ℝ E) :
    ∃ A B : Set (sphere (0 : F) 1), IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
      (range σ)ᶜ = A ∪ B ∧ IsPathConnected A ∧ IsPathConnected B ∧
      MapsTo b (univ ×ˢ Ioi 0) A ∧ MapsTo b (univ ×ˢ Iio 0) B ∧
      (∀ y ∈ A, connectedComponentIn (range σ)ᶜ y = A) ∧
      (∀ y ∈ B, connectedComponentIn (range σ)ᶜ y = B) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : PreconnectedSpace (sphere (0 : E) 1) := Subtype.preconnectedSpace
    (isConnected_sphere (by rw [← finrank_eq_rank]; exact_mod_cast hE) 0 zero_le_one).2
  have : FiniteDimensional ℝ F := .of_finrank_pos (by omega)
  have : PreconnectedSpace (sphere (0 : F) 1) := Subtype.preconnectedSpace
    (isConnected_sphere (by rw [← finrank_eq_rank]; exact_mod_cast (by omega : 1 < finrank ℝ F))
      0 zero_le_one).2
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨A, B, hA, hB, hAB, hcompl, hpos, hneg⟩ := hb.exists_isOpen_compl_range_eq_union
    (not_isPreconnected_compl_range_sphere hEF hb.continuous hb.injective)
  have hcard := natCard_connectedComponents_sphere_compl_range_eq_two hEF hb.continuous
    hb.injective
  have hAx : b (x, 1) ∈ A := hpos ⟨mem_univ x, by norm_num⟩
  have hBx : b (x, -1) ∈ B := hneg ⟨mem_univ x, by norm_num⟩
  have hAc : ∀ y ∈ A, connectedComponentIn (range σ)ᶜ y = A := fun y hy ↦
    connectedComponentIn_eq_of_natCard_eq_two hcard hA hB hAB hcompl.symm ⟨_, hBx⟩ hy
  have hBc : ∀ y ∈ B, connectedComponentIn (range σ)ᶜ y = B := fun y hy ↦
    connectedComponentIn_eq_of_natCard_eq_two hcard hB hA hAB.symm
      (hcompl.trans (union_comm _ _)).symm ⟨_, hAx⟩ hy
  -- Transport local path connectedness from the Euclidean sphere.
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) = finrank ℝ E + 1) :=
    ⟨by simp⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (finrank ℝ E)))
    (sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) 1)
  have := (sphereHomeomorphOfFinrankEq (F := F)
    (E := EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) (by simp [hEF])).locallyPathConnectedSpace
  refine ⟨A, B, hA, hB, hAB, hcompl, ?_, ?_, hpos, hneg, hAc, hBc⟩
  · apply hA.isConnected_iff_isPathConnected.1
    rw [← hAc _ hAx]
    exact isConnected_connectedComponentIn_iff.2 (hcompl.ge (Or.inl hAx))
  · apply hB.isConnected_iff_isPathConnected.1
    rw [← hBc _ hBx]
    exact isConnected_connectedComponentIn_iff.2 (hcompl.ge (Or.inr hBx))

/-- *The two sides of a bicollar lie in different complementary domains.* Let {lean}`b` be a
bicollar of a map {lean}`σ` from the unit sphere $`S^{m-1}` of a real normed space of dimension
$`m \ge 2` into the unit sphere $`S^m` of a real normed space of dimension $`m + 1`. The connected
components, in the complement of the image of {lean}`σ`, of a point of the positive side of the
collar and of a point of its negative side are disjoint. -/
theorem disjoint_connectedComponentIn_compl_range (hb : IsBicollar σ b)
    (hEF : finrank ℝ F = finrank ℝ E + 1) (hE : 1 < finrank ℝ E)
    (x x' : sphere (0 : E) 1) {t t' : ℝ} (ht : 0 < t) (ht' : t' < 0) :
    Disjoint (connectedComponentIn (range σ)ᶜ (b (x, t)))
      (connectedComponentIn (range σ)ᶜ (b (x', t'))) := by
  obtain ⟨A, B, -, -, hAB, -, -, -, hpos, hneg, hAc, hBc⟩ :=
    hb.exists_connectedComponentIn_eq hEF hE
  rw [hAc _ (hpos ⟨mem_univ x, mem_Ioi.2 ht⟩), hBc _ (hneg ⟨mem_univ x', mem_Iio.2 ht'⟩)]
  exact hAB

/-- When $`\operatorname{finrank}(\mathbb{R}, E) = 0` and
$`\operatorname{finrank}(\mathbb{R}, F) = 1`, $`S(E)` is empty and $`S(F)` is discrete, so
{lean}`range σ = ∅` and every complementary component in $`S(F)` is a singleton
{lean}`({y} : Set (sphere (0 : F) 1))`. -/
private lemma connectedComponentIn_compl_range_of_finrank_eq_zero
    (hEF : finrank ℝ F = finrank ℝ E + 1) (h0 : finrank ℝ E = 0) (hi : Injective σ)
    (y : sphere (0 : F) 1) :
    range σ = ∅ ∧ connectedComponentIn (range σ)ᶜ y = {y} := by
  have : FiniteDimensional ℝ E := finiteDimensional_of_injective_sphere hEF hi
  have : Subsingleton E := finrank_zero_iff.1 h0
  have : IsEmpty (sphere (0 : E) 1) :=
    isEmpty_coe_sort.2 (sphere_eq_empty_of_subsingleton one_ne_zero)
  have hrange : range σ = ∅ := range_eq_empty σ
  have := discreteTopology_sphere_of_finrank_eq_one (hEF.trans (by rw [h0])) (0 : F) 1
  refine ⟨hrange, ?_⟩
  rw [hrange, compl_empty, connectedComponentIn_univ]
  exact connectedComponent_eq_singleton y

variable (hb : IsBicollar σ b) (hEF : finrank ℝ F = finrank ℝ E + 1)
include hb hEF

/-- *The closure of a complementary domain of a bicollared sphere ($`m \ge 0`).* Let {lean}`b` be a
bicollar of a map {lean}`σ` from the unit sphere $`S^{m-1}` of a real normed space of dimension $`m`
into the unit sphere $`S^m` of a real normed space of dimension $`m + 1`. The closure of a connected
component of the complement of the image of {lean}`σ` is that component together with the image of
{lean}`σ`. -/
theorem closure_connectedComponentIn_compl_range {y : sphere (0 : F) 1} (hy : y ∉ range σ) :
    closure (connectedComponentIn (range σ)ᶜ y) = connectedComponentIn (range σ)ᶜ y ∪ range σ := by
  obtain h0 | h1 | hgt : finrank ℝ E = 0 ∨ finrank ℝ E = 1 ∨ 1 < finrank ℝ E := by omega
  · obtain ⟨hrange, hcomp⟩ :=
      connectedComponentIn_compl_range_of_finrank_eq_zero hEF h0 hb.injective y
    rw [hcomp, hrange, closure_singleton, union_empty]
  · exact closure_connectedComponentIn_compl_range_of_finrank_eq_one hEF h1 hb.injective hy
  · obtain ⟨A, B, hA, hB, hAB, hcompl, -, -, hpos, hneg, hAc, hBc⟩ :=
      hb.exists_connectedComponentIn_eq hEF hgt
    rcases (hcompl ▸ hy : y ∈ A ∪ B) with hyA | hyB
    · rw [hAc y hyA]
      exact hb.closure_eq_union_range hB hAB hcompl (by simp) hpos
    · rw [hBc y hyB]
      exact hb.closure_eq_union_range hA hAB.symm (hcompl.trans (union_comm _ _)) (by simp) hneg

/-- *The frontier of a complementary domain of a bicollared sphere ($`m \ge 0`).* Let {lean}`b` be a
bicollar of a map {lean}`σ` from the unit sphere $`S^{m-1}` of a real normed space of dimension $`m`
into the unit sphere $`S^m` of a real normed space of dimension $`m + 1`. The frontier of a
connected component of the complement of the image of {lean}`σ` is the image of {lean}`σ`. -/
theorem frontier_connectedComponentIn_compl_range {y : sphere (0 : F) 1} (hy : y ∉ range σ) :
    frontier (connectedComponentIn (range σ)ᶜ y) = range σ := by
  obtain h0 | h1 | hgt : finrank ℝ E = 0 ∨ finrank ℝ E = 1 ∨ 1 < finrank ℝ E := by omega
  · obtain ⟨hrange, hcomp⟩ :=
      connectedComponentIn_compl_range_of_finrank_eq_zero hEF h0 hb.injective y
    have := discreteTopology_sphere_of_finrank_eq_one (hEF.trans (by rw [h0])) (0 : F) 1
    rw [hcomp, hrange, IsClopen.frontier_eq ⟨isClosed_discrete _, isOpen_discrete _⟩]
  · exact frontier_connectedComponentIn_compl_range_of_finrank_eq_one hEF h1 hb.injective hy
  · obtain ⟨A, B, hA, hB, hAB, hcompl, -, -, hpos, hneg, hAc, hBc⟩ :=
      hb.exists_connectedComponentIn_eq hEF hgt
    rcases (hcompl ▸ hy : y ∈ A ∪ B) with hyA | hyB
    · rw [hAc y hyA]
      exact hb.frontier_eq_range hA hB hAB hcompl (by simp) hpos
    · rw [hBc y hyB]
      exact hb.frontier_eq_range hB hA hAB.symm (hcompl.trans (union_comm _ _)) (by simp) hneg

variable {φ : sphere (0 : F) 1 → ℝ} (hφ : Continuous φ) (hφσ : ∀ y, φ y = 0 ↔ y ∈ range σ)
include hφ hφσ

/-- *The closed positive domain of a function vanishing exactly on a bicollared sphere.* Let
{lean}`b` be a bicollar of a map {lean}`σ` from the unit sphere $`S^{m-1}` of a real normed space of
dimension $`m` into the unit sphere $`S^m` of a real normed space of dimension $`m + 1`, and let
{lean}`φ` be a continuous function on $`S^m` vanishing exactly on the image of {lean}`σ` and taking
both signs. Then the closure of the set where {lean}`φ` is positive is the set where it is
nonnegative. -/
theorem closure_setOf_pos {y z : sphere (0 : F) 1} (hy : 0 < φ y) (hz : φ z < 0) :
    closure {w | 0 < φ w} = {w | 0 ≤ φ w} := by
  have hyσ : y ∉ range σ := fun h ↦ hy.ne' ((hφσ y).2 h)
  rw [← connectedComponentIn_compl_range_eq_setOf_pos hEF hb.continuous hb.injective hφ hφσ hz hy,
    hb.closure_connectedComponentIn_compl_range hEF hyσ,
    connectedComponentIn_compl_range_eq_setOf_pos hEF hb.continuous hb.injective hφ hφσ hz hy]
  ext w
  simp only [mem_union, mem_ofPred_eq, ← hφσ, le_iff_lt_or_eq, eq_comm]

/-- *The closed negative domain of a function vanishing exactly on a bicollared sphere.* Let
{lean}`b` be a bicollar of a map {lean}`σ` from the unit sphere $`S^{m-1}` of a real normed space of
dimension $`m` into the unit sphere $`S^m` of a real normed space of dimension $`m + 1`, and let
{lean}`φ` be a continuous function on $`S^m` vanishing exactly on the image of {lean}`σ` and taking
both signs. Then the closure of the set where {lean}`φ` is negative is the set where it is
nonpositive. -/
theorem closure_setOf_neg {y z : sphere (0 : F) 1} (hy : 0 < φ y) (hz : φ z < 0) :
    closure {w | φ w < 0} = {w | φ w ≤ 0} := by
  have hzσ : z ∉ range σ := fun h ↦ hz.ne ((hφσ z).2 h)
  rw [← connectedComponentIn_compl_range_eq_setOf_neg hEF hb.continuous hb.injective hφ hφσ hy hz,
    hb.closure_connectedComponentIn_compl_range hEF hzσ,
    connectedComponentIn_compl_range_eq_setOf_neg hEF hb.continuous hb.injective hφ hφσ hy hz]
  ext w
  simp only [mem_union, mem_ofPred_eq, ← hφσ, le_iff_lt_or_eq]

end IsBicollar

end TauCeti
