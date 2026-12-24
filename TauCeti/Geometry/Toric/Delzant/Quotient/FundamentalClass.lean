/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Cohomology.LocalEvaluation
public import TauCeti.Geometry.Toric.Delzant.FacetRing.PointClass
public import TauCeti.Geometry.Toric.Delzant.Quotient.CohomologyRing
public import TauCeti.Geometry.Toric.Delzant.Quotient.Integral
public import TauCeti.Geometry.Toric.Delzant.Quotient.Manifold
public import TauCeti.Geometry.Toric.Delzant.Quotient.Vertex
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.TopHomology
import TauCeti.Geometry.Toric.Delzant.Quotient.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Top-degree classes of a Delzant toric manifold and the facet monomials of a vertex

Let $`i`, an additive group homomorphism from $`N` to $`V`, be an integral lattice, $`(u, c)` the
facet presentation of a Delzant polytope $`\Delta \subseteq V^*` with $`n = \dim V`, and
$`M_{\Delta}` its symplectic toric manifold ({name}`TauCeti.Toric.DelzantQuotient` of $`i`, $`u`,
$`c`), a compact connected manifold of dimension $`2n` for the atlas
{name}`TauCeti.Toric.IsDelzant.delzantQuotientChartedSpace`. This file describes the top integral
cohomology $`H^{2n}(M_{\Delta}; \mathbb{Z})` through the fundamental class, and shows that the
product of the facet classes of the facets through a vertex is supported at the point over that
vertex.

* *Orientability.* The integral top homology $`H_{2n}(M_{\Delta}; \mathbb{Z})` has rank one: its
  rank is the top Betti number $`b_{2n}(M_{\Delta}) = 1`
  ({name}`TauCeti.Toric.IsDelzant.bettiNumber_delzantQuotient_two_mul_finrank`). A compact connected
  manifold with nonzero integral top homology is orientable
  ({name}`TauCeti.nontrivial_singularHomology_iff_nonempty_homologicalOrientation`), so
  $`M_{\Delta}` has a homological orientation
  ({forward}`TauCeti.Toric.IsDelzant.nonempty_homologicalOrientation_delzantQuotient`).
* *Generators of the top cohomology.* The integral homology of $`M_{\Delta}` is free
  ({name}`TauCeti.Toric.IsDelzant.free_singularHomology_int_delzantQuotient`). So for every
  orientation of $`M_{\Delta}`, a class of $`H^{2n}(M_{\Delta}; \mathbb{Z})` generates it exactly
  when it takes the value $`1` or $`-1` on the fundamental class
  ({forward}`TauCeti.Toric.IsDelzant.span_singleton_eq_top_iff_isUnit_evalFundamentalClass`).
* *Localization at a vertex.* Let $`v` be a vertex of $`\Delta` and $`p` the point of $`M_{\Delta}`
  over it, the fixed point of the torus with $`\mu_{\Delta}(p) = v`. The facet divisors
  $`\mu_{\Delta}^{-1}(F_j)` of the facets through $`v` meet only in $`p`
  ({name}`TauCeti.Toric.DelzantQuotient.setOf_exists_reducedMomentMap_apply_ne_eq_compl_singleton`).
  Every facet class $`D_j` comes from the cohomology of $`M_{\Delta}` relative to the complement of
  its facet divisor, so the cup product $`D_{j_1} \smile \cdots \smile D_{j_n}` of the facet classes
  of the facets through $`v` comes from
  $`H^{2n}(M_{\Delta}, M_{\Delta} \setminus \{p\}; \mathbb{Z})`
  ({forward}`TauCeti.Toric.IsDelzant.facetMonomial_mem_range_singularCohomologyπ_compl_singleton`).
  Its value on the fundamental class is therefore the local evaluation at $`p` of any such relative
  class
  ({name}`TauCeti.HomologicalOrientation.evalFundamentalClass_id_singularCohomologyπ_compl_singleton`),
  and this facet monomial generates $`H^{2n}(M_{\Delta}; \mathbb{Z})` exactly when that local
  evaluation is $`\pm1`
  ({forward}`TauCeti.Toric.IsDelzant.span_facetMonomial_eq_top_iff_isUnit_localEval`).
* *The point class.* The homomorphism from the facet ring to the cohomology ring sends the point
  class to the facet monomial of every vertex
  ({name}`TauCeti.Toric.IsDelzant.facetRingAlgHom_pointClass`). So the image of the point class
  generates $`H^{2n}(M_{\Delta}; \mathbb{Z})` exactly when the local evaluation above is $`\pm1`
  ({forward}`TauCeti.Toric.IsDelzant.span_facetRingAlgHom_pointClass_eq_top_iff_isUnit_localEval`).

That the image of the point class generates $`H^{2n}(M_{\Delta}; \mathbb{Z})` is the top-degree part
of the theorem of Danilov and Jurkiewicz. The results above reduce it to a computation in a
neighbourhood of $`p`, where the vertex chart ({name}`TauCeti.Toric.DelzantQuotient.vertexChart`)
identifies $`M_{\Delta}` with an open subset of $`\mathbb{C}^n` and the facet divisors through $`v`
with the coordinate hyperplanes. That local computation is not made here.

## Main results

* {forward}`TauCeti.Toric.IsDelzant.nonempty_homologicalOrientation_delzantQuotient`: $`M_{\Delta}`
  is orientable.
* {forward}`TauCeti.Toric.IsDelzant.span_singleton_eq_top_iff_isUnit_evalFundamentalClass`: a class
  generates $`H^{2n}(M_{\Delta}; \mathbb{Z})` exactly when its value on the fundamental class is
  $`\pm1`.
* {forward}`TauCeti.Toric.IsDelzant.facetMonomial_mem_range_singularCohomologyπ_compl_singleton`:
  the facet monomial of a vertex comes from the cohomology relative to the complement of the point
  over the vertex.
* {forward}`TauCeti.Toric.IsDelzant.span_facetMonomial_eq_top_iff_isUnit_localEval`: the facet
  monomial of a vertex generates $`H^{2n}(M_{\Delta}; \mathbb{Z})` exactly when its local evaluation
  at a point carrying it is $`\pm1`.
* {forward}`TauCeti.Toric.IsDelzant.span_facetRingAlgHom_pointClass_eq_top_iff_isUnit_localEval`:
  the image of the point class generates $`H^{2n}(M_{\Delta}; \mathbb{Z})` exactly when that local
  evaluation is $`\pm1`.

## References

* W. Fulton, _Introduction to Toric Varieties_, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 5.2 (the cohomology ring of a smooth projective toric variety).
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.26 (the top homology of a closed orientable manifold).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module Set

namespace TauCeti.Toric

/-- The coefficients `ULift ℤ` of integral Euler and Chern classes. -/
local notation "𝐙" => ModuleCat.of ℤ (ULift ℤ)

namespace IsDelzant

-- The character lines, their first Chern classes and fundamental classes are built for `Type`.
variable {ι N V : Type} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} [Fintype ι] [FiniteDimensional ℝ V]
  (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

/-- The model space `ℝ²ⁿ` of the atlas `TauCeti.Toric.IsDelzant.delzantQuotientChartedSpace`. -/
local notation "𝐄" => ProperSMul.QuotientModelSpace (kernelTorusLieAlgebra i u)
  (Fin (Fintype.card ι + finrank ℝ V) → ℝ)

/-! ### The fundamental class -/

/-- *A Delzant toric manifold is orientable.* The toric manifold $`M_{\Delta}` of a Delzant
polytope, with its atlas modelled on $`\mathbb{R}^{2n}` for $`n = \dim V`, has a homological
orientation in degree $`2n`. -/
theorem nonempty_homologicalOrientation_delzantQuotient :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hi.t2Space_delzantQuotient (u := u) (c := c)
    Nonempty (HomologicalOrientation (DelzantQuotient i u c) 𝐄 (2 * finrank ℝ V)) := by
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hi.t2Space_delzantQuotient (u := u) (c := c)
  have := compactSpace_delzantQuotient (c := c) hΔ.isBounded
  have := hΔ.connectedSpace_delzantQuotient hi
  rw [← nontrivial_singularHomology_iff_nonempty_homologicalOrientation
    (hΔ.finrank_delzantQuotientModelSpace hi)]
  -- The rank of `H₂ₙ(M_Δ; ℤ)` and the top Betti number are the same count of vertices.
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  have h : finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * finrank ℝ V)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (DelzantQuotient i u c))) = 1 := by
    rw [hΔ.finrank_singularHomology_int_delzantQuotient_eq_ncard hi hx,
      ← hΔ.bettiNumber_delzantQuotient_eq_ncard hi ℚ hx,
      hΔ.bettiNumber_delzantQuotient_two_mul_finrank hi ℚ]
  exact Module.nontrivial_of_finrank_pos (h ▸ one_pos)

/-- *The top integral cohomology of a Delzant toric manifold is generated by the classes with value
$`\pm1` on the fundamental class.* For every homological orientation {lean}`o` of $`M_{\Delta}`, in
its dimension $`2n`, a class $`x \in H^{2n}(M_{\Delta}; \mathbb{Z})` spans
$`H^{2n}(M_{\Delta}; \mathbb{Z})` exactly when $`\langle x, [M_{\Delta}]\rangle` is a unit of
$`\mathbb{Z}`. -/
theorem span_singleton_eq_top_iff_isUnit_evalFundamentalClass {n : ℕ}
    (o : letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hi.t2Space_delzantQuotient (u := u) (c := c)
      HomologicalOrientation (DelzantQuotient i u c) 𝐄 n) (hn : finrank ℝ 𝐄 = n)
    (x : (TopCat.of (DelzantQuotient i u c)).singularCohomology 𝐙 ℤ 𝐙 n) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hi.t2Space_delzantQuotient (u := u) (c := c)
    haveI := compactSpace_delzantQuotient (c := c) hΔ.isBounded
    Submodule.span ℤ {x} = ⊤ ↔
      IsUnit (o.evalFundamentalClass hn 𝐙 (ContinuousMap.id _) x).down := by
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hi.t2Space_delzantQuotient (u := u) (c := c)
  have := compactSpace_delzantQuotient (c := c) hΔ.isBounded
  have := hΔ.connectedSpace_delzantQuotient hi
  -- The integral homology of `M_Δ` is free, hence projective, in every degree.
  exact o.span_singleton_eq_top_iff_isUnit_evalFundamentalClass hn (fun j _ ↦
    ModuleCat.projective_of_free (hΔ.free_singularHomology_int_delzantQuotient hi j).chooseBasis) x

/-! ### The facet monomial of a vertex -/

/-- *The facet monomial of a vertex is supported at the point over the vertex.* Let {lean}`v` be a
vertex of $`\Delta`, {lean}`p` the point of $`M_{\Delta}` over it and {lean}`l` a list of the facets
through {lean}`v`. The cup product $`D_{j_1} \smile \cdots \smile D_{j_r}` of the facet classes of
{lean}`l` is the image of a class of $`H^{2r}(M_{\Delta}, M_{\Delta} \setminus \{p\}; \mathbb{Z})`.
-/
theorem facetMonomial_mem_range_singularCohomologyπ_compl_singleton
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    {v : StrongDual ℝ V} (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
    {l : List ι} (hl : ∀ j, j ∈ l ↔ j ∈ activeSet (facetPairing i u) c v)
    {p : DelzantQuotient i u c} (hp : DelzantQuotient.reducedMomentMap hβ p = v) :
    hΔ.facetMonomial hi l ∈ range ((TopPair.ofSubset (X := TopCat.of (DelzantQuotient i u c))
      ({p}ᶜ : Set (DelzantQuotient i u c))).singularCohomologyπ 𝐙 ℤ 𝐙 (2 * l.length)) := by
  have h := hΔ.facetMonomial_mem_range_singularCohomologyπ hi hβ l
  rwa [DelzantQuotient.setOf_exists_reducedMomentMap_apply_ne_eq_compl_singleton hβ hi hv hl hp]
    at h

/-- *The facet monomial of a vertex generates the top cohomology exactly when its local evaluation
is $`\pm1`.* Let {lean}`v` be a vertex of $`\Delta`, {lean}`p` a point of $`M_{\Delta}`, {lean}`l` a
list enumerating the facets through {lean}`v` once each, and {lean}`o` a homological orientation of
$`M_{\Delta}`. For every class $`r \in H^{2n}(M_{\Delta}, M_{\Delta} \setminus \{p\}; \mathbb{Z})`
whose image in $`H^{2n}(M_{\Delta}; \mathbb{Z})` is the facet monomial
$`D_{j_1} \smile \cdots \smile D_{j_n}` of {lean}`l`, the facet monomial spans
$`H^{2n}(M_{\Delta}; \mathbb{Z})` exactly when the local evaluation of {lean}`r` at {lean}`p` is a
unit of $`\mathbb{Z}`. When {lean}`p` is the point over {lean}`v`, such classes {lean}`r` exist
({name}`TauCeti.Toric.IsDelzant.facetMonomial_mem_range_singularCohomologyπ_compl_singleton`). -/
theorem span_facetMonomial_eq_top_iff_isUnit_localEval
    {v : StrongDual ℝ V} (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
    {l : List ι} (hl : ∀ j, j ∈ l ↔ j ∈ activeSet (facetPairing i u) c v) (hnd : l.Nodup)
    {p : DelzantQuotient i u c}
    (o : letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hi.t2Space_delzantQuotient (u := u) (c := c)
      HomologicalOrientation (DelzantQuotient i u c) 𝐄 (2 * l.length))
    {r : (TopPair.ofSubset (X := TopCat.of (DelzantQuotient i u c))
      ({p}ᶜ : Set (DelzantQuotient i u c))).singularCohomology 𝐙 ℤ 𝐙 (2 * l.length)}
    (hr : (TopPair.ofSubset (X := TopCat.of (DelzantQuotient i u c))
      ({p}ᶜ : Set (DelzantQuotient i u c))).singularCohomologyπ 𝐙 ℤ 𝐙 (2 * l.length) r =
        hΔ.facetMonomial hi l) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hi.t2Space_delzantQuotient (u := u) (c := c)
    Submodule.span ℤ {hΔ.facetMonomial hi l} = ⊤ ↔
      IsUnit (o.localEval 𝐙 r (ContinuousMap.id _) p).down := by
  classical
  let _ := hΔ.delzantQuotientChartedSpace hi
  have := hi.t2Space_delzantQuotient (u := u) (c := c)
  have := compactSpace_delzantQuotient (c := c) hΔ.isBounded
  -- `l` lists the `n` facets through the smooth vertex `v`, so `M_Δ` has dimension `2 · #l`.
  have hlen : l.length = finrank ℝ V := by
    rw [← hi.finrank_eq, ← (hΔ.isSmoothVertex v hv).ncard_activeSet,
      ← List.toFinset_card_of_nodup hnd, ← ncard_coe_finset]
    congr 1
    ext j
    simp [hl]
  have hn : finrank ℝ 𝐄 = 2 * l.length := by
    rw [hΔ.finrank_delzantQuotientModelSpace hi, hlen]
  rw [hΔ.span_singleton_eq_top_iff_isUnit_evalFundamentalClass hi o hn, ← hr,
    o.evalFundamentalClass_id_singularCohomologyπ_compl_singleton 𝐙 hn p r]

/-! ### The point class -/

/-- *The point class goes to a generator exactly when the local evaluation at a vertex is $`\pm1`.*
Let {lean}`v` be a vertex of $`\Delta`, {lean}`p` a point of $`M_{\Delta}`, {lean}`l` a list
enumerating the facets through {lean}`v` once each, and {lean}`o` a homological orientation of
$`M_{\Delta}`. For every class $`r \in H^{2n}(M_{\Delta}, M_{\Delta} \setminus \{p\}; \mathbb{Z})`
whose image in $`H^{2n}(M_{\Delta}; \mathbb{Z})` is the facet monomial of {lean}`l`, the
degree-$`2n` component of the image of the point class of the facet ring spans
$`H^{2n}(M_{\Delta}; \mathbb{Z})` exactly when the local evaluation of {lean}`r` at {lean}`p` is a
unit of $`\mathbb{Z}`. When {lean}`p` is the point over {lean}`v`, such classes {lean}`r` exist
({name}`TauCeti.Toric.IsDelzant.facetMonomial_mem_range_singularCohomologyπ_compl_singleton`). -/
theorem span_facetRingAlgHom_pointClass_eq_top_iff_isUnit_localEval
    {v : StrongDual ℝ V} (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
    {l : List ι} (hl : ∀ j, j ∈ l ↔ j ∈ activeSet (facetPairing i u) c v) (hnd : l.Nodup)
    {p : DelzantQuotient i u c}
    (o : letI := hΔ.delzantQuotientChartedSpace hi
      haveI := hi.t2Space_delzantQuotient (u := u) (c := c)
      HomologicalOrientation (DelzantQuotient i u c) 𝐄 (2 * l.length))
    {r : (TopPair.ofSubset (X := TopCat.of (DelzantQuotient i u c))
      ({p}ᶜ : Set (DelzantQuotient i u c))).singularCohomology 𝐙 ℤ 𝐙 (2 * l.length)}
    (hr : (TopPair.ofSubset (X := TopCat.of (DelzantQuotient i u c))
      ({p}ᶜ : Set (DelzantQuotient i u c))).singularCohomologyπ 𝐙 ℤ 𝐙 (2 * l.length) r =
        hΔ.facetMonomial hi l) :
    letI := hΔ.delzantQuotientChartedSpace hi
    haveI := hi.t2Space_delzantQuotient (u := u) (c := c)
    Submodule.span ℤ {hΔ.facetRingAlgHom hi (hΔ.pointClass ℤ hi) l.length} = ⊤ ↔
      IsUnit (o.localEval 𝐙 r (ContinuousMap.id _) p).down := by
  let e := (TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv (2 * l.length)
  rw [hΔ.facetRingAlgHom_pointClass hi hv hl hnd, DirectSum.of_eq_same,
    e.span_singleton_apply_eq_top_iff]
  exact hΔ.span_facetMonomial_eq_top_iff_isUnit_localEval hi hv hl hnd o hr

end IsDelzant

end TauCeti.Toric
