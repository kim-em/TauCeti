/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.FacetRing.Graded
public import TauCeti.Geometry.Toric.Delzant.FacetRing.PointClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The top degree of the facet ring of a Delzant polytope

Let $`\Delta = \{x \mid c_j \le \langle x, u_j \rangle \text{ for every } j\}` be a Delzant
polytope, with primitive inward normals $`u : \iota \to N` in an integral lattice an additive group
homomorphism $`i` from $`N` to $`V` of rank $`n`, and let
$`\operatorname{FacetRing}(i, u, c, k) = k[D_j \mid j \in \iota] / (I_{SR} + J)` be its facet
presentation ring ({name}`TauCeti.Toric.FacetRing`), the expected presentation of the cohomology of
the symplectic toric manifold $`M_{\Delta}`, with $`D_j` in degree $`1` (cohomological degree $`2`).
This file shows that the facet ring stops in degree $`n`, and that its degree-$`n` part is free of
rank one over $`k`, with basis the point class $`\operatorname{pt}`
({name}`TauCeti.Toric.IsDelzant.pointClass`), the common class of the monomials
$`\prod_{j \in A(v)} D j` of the facets through the vertices $`v`:

* the degree-$`m` part vanishes for $`m > n`
  ({forward}`TauCeti.Toric.IsDelzant.facetRingHomogeneousSubmodule_eq_bot`);
* the degree-$`n` part is $`k \cdot pt`
  ({forward}`TauCeti.Toric.IsDelzant.facetRingHomogeneousSubmodule_finrank_eq_span_pointClass`), and
  $`a \cdot pt = 0` only for $`a = 0`
  ({forward}`TauCeti.Toric.IsDelzant.smul_pointClass_eq_zero_iff`), so over a nontrivial ring
  $`pt \ne 0` and the degree-$`n` part has rank one
  ({forward}`TauCeti.Toric.IsDelzant.finrank_facetRingHomogeneousSubmodule_finrank`).

This is the algebraic form of the fact that the compact connected $`2n`-manifold $`M_{\Delta}` has
cohomology up to degree $`2n`, with $`H^{2n}(M_{\Delta})` spanned by the class of a point.

*Descending edges.* Choose a direction $`x \in V` on which no edge vector of $`\Delta` vanishes. The
degree-$`m` part of the facet ring has a basis given by the descending monomials of the vertices
with exactly $`m` descending edges ({name}`TauCeti.Toric.IsDelzant.facetRingHomogeneousBasis`). The
descending facets of a vertex are among the $`n` facets through it, so no vertex has more than $`n`
descending edges ({name}`TauCeti.Toric.IsDelzant.card_descendingFacets_le`), and a vertex has
exactly $`n` of them when all the facets through it descend
({name}`TauCeti.Toric.IsDelzant.card_descendingFacets_eq_finrank_iff`). The descending monomial of
such a vertex is the monomial of all the facets through it, whose class is the point class.

*The top vertex.* A vertex at which all edges descend is the unique maximum of
$`\langle\cdot, x\rangle` on $`\Delta`
({name}`TauCeti.Toric.IsDelzant.apply_lt_apply_of_card_descendingFacets_eq_finrank`), by the
comparison of a point with a smooth vertex
({name}`TauCeti.Toric.IsSmoothVertex.eq_or_apply_lt_apply`) applied to $`-x`. Conversely, along each
edge leaving a vertex $`v` at which $`\langle\cdot, x\rangle` is maximal among the vertices, the
value of $`\langle\cdot, x\rangle` decreases, so all edges descend at $`v`
({name}`TauCeti.Toric.IsDelzant.card_descendingFacets_eq_finrank_iff_forall_apply_le`). Hence
exactly one vertex has $`n` descending edges
({name}`TauCeti.Toric.IsDelzant.existsUnique_card_descendingFacets_eq_finrank`), and its descending
monomial spans the degree-$`n` part freely.

## Main results

* {forward}`TauCeti.Toric.IsDelzant.facetRingHomogeneousSubmodule_eq_bot`: the facet ring vanishes
  in degrees above $`\operatorname{rank} N`.
* {forward}`TauCeti.Toric.IsDelzant.facetRingHomogeneousSubmodule_finrank_eq_span_pointClass`: the
  degree-$`\operatorname{rank} N` part of the facet ring is spanned by the point class.
* {forward}`TauCeti.Toric.IsDelzant.mk_eq_zero_of_isHomogeneous`: the classes of homogeneous
  polynomials of degree above the rank vanish.
* {forward}`TauCeti.Toric.IsDelzant.mk_neg_supportClass_pow_eq_zero`: the powers of the class
  $`-\sum_j c_j D_j` beyond the rank vanish.
* {forward}`TauCeti.Toric.IsDelzant.smul_pointClass_eq_zero_iff`,
  {forward}`TauCeti.Toric.IsDelzant.pointClass_ne_zero`: the point class is linearly independent,
  and nonzero over a nontrivial ring.
* {forward}`TauCeti.Toric.IsDelzant.finrank_facetRingHomogeneousSubmodule_finrank`: the
  degree-$`\operatorname{rank} N` part of the facet ring has rank one.

## References

* W. Fulton, _Introduction to Toric Varieties_, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 5.2.
* V. Guillemin, _Moment Maps and Combinatorial Invariants of Hamiltonian $`T^n`-spaces_,
  Birkhäuser, 1994, Chapter 1 and Appendix 2.
-/

public section

noncomputable section

open Set MvPolynomial

namespace TauCeti.Toric

namespace IsDelzant

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} {k : Type*} [CommRing k]
  (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i) {x : V}

/-- The descending monomial of a vertex with $`\operatorname{rank} N` descending edges has the point
class as its class in the facet ring. -/
theorem mk_descendingMonomial_eq_pointClass {v : (facetPolyhedron i u c).extremePoints ℝ}
    (hv : (hΔ.descendingFacets hi x v).card = Module.finrank ℤ N) :
    Ideal.Quotient.mk (facetIdeal i u c k) (hΔ.descendingMonomial k hi x v) =
      hΔ.pointClass k hi := by
  rw [← hΔ.mk_activeMonomial_eq_pointClass hi v, descendingMonomial_def, activeMonomial_def]
  congr 2
  ext j
  rw [Finite.mem_toFinset, ← Finset.mem_coe, (hΔ.card_descendingFacets_eq_finrank_iff hi v).1 hv]

/-! ### The graded pieces in degrees at least $`\operatorname{rank} N` -/

variable (k)

include hΔ hi in
/-- *The facet ring stops in degree $`\operatorname{rank} N`.* The degree-{lean}`m` part of the
facet ring of a Delzant polytope vanishes for $`m > \operatorname{rank} N`. -/
theorem facetRingHomogeneousSubmodule_eq_bot {m : ℕ} (hm : Module.finrank ℤ N < m) :
    facetRingHomogeneousSubmodule i u c k m = ⊥ := by
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  rw [← hΔ.span_range_mk_facetIdeal_descendingMonomial_eq_facetRingHomogeneousSubmodule hi hx m]
  have : IsEmpty {v : (facetPolyhedron i u c).extremePoints ℝ //
      (hΔ.descendingFacets hi x v).card = m} :=
    ⟨fun v ↦ (hΔ.card_descendingFacets_le hi v.val).not_gt (v.property ▸ hm)⟩
  rw [range_eq_empty, Submodule.span_empty]

include hΔ hi in
/-- *The facet ring vanishes above the rank.* In the facet ring of a Delzant polytope, the class
of a homogeneous polynomial of degree $`m > \operatorname{rank} N` vanishes. -/
theorem mk_eq_zero_of_isHomogeneous {m : ℕ} {p : MvPolynomial ι k} (hp : p.IsHomogeneous m)
    (hm : Module.finrank ℤ N < m) : Ideal.Quotient.mk (facetIdeal i u c k) p = 0 := by
  have h := mk_mem_facetRingHomogeneousSubmodule (i := i) (u := u) (c := c) hp
  rw [hΔ.facetRingHomogeneousSubmodule_eq_bot k hi hm] at h
  exact (Submodule.mem_bot k).1 h

include hΔ hi in
/-- *Powers of the support class beyond the rank vanish.* In the facet ring of a Delzant polytope,
the {lean}`m`-th power of the class $`-\sum_j c_j D_j` vanishes for $`m > \operatorname{rank} N`,
since it has degree {lean}`m`. -/
theorem mk_neg_supportClass_pow_eq_zero {m : ℕ} (hm : Module.finrank ℤ N < m) :
    Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c) ^ m = 0 := by
  have hp := (isHomogeneous_supportClass c).neg.pow m
  rw [one_mul] at hp
  rw [← map_pow]
  exact hΔ.mk_eq_zero_of_isHomogeneous ℝ hi hp hm

/-- The point class lies in the degree-$`\operatorname{rank} N` part of the facet ring. -/
theorem pointClass_mem_facetRingHomogeneousSubmodule :
    hΔ.pointClass k hi ∈ facetRingHomogeneousSubmodule i u c k (Module.finrank ℤ N) := by
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  obtain ⟨v, hv, -⟩ := hΔ.existsUnique_card_descendingFacets_eq_finrank hi hx
  rw [← hΔ.mk_descendingMonomial_eq_pointClass hi hv, ← hv]
  exact mk_mem_facetRingHomogeneousSubmodule (hΔ.isHomogeneous_descendingMonomial hi v)

/-- *The top degree of the facet ring is spanned by the point class.* The
degree-$`\operatorname{rank} N` part of the facet ring of a Delzant polytope is $`k \cdot pt`. -/
theorem facetRingHomogeneousSubmodule_finrank_eq_span_pointClass :
    facetRingHomogeneousSubmodule i u c k (Module.finrank ℤ N) = k ∙ hΔ.pointClass k hi := by
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  obtain ⟨v, hv, -⟩ := hΔ.existsUnique_card_descendingFacets_eq_finrank hi hx
  rw [← hΔ.span_range_mk_facetIdeal_descendingMonomial_eq_facetRingHomogeneousSubmodule hi hx]
  congr 1
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨v, hv⟩, hΔ.mk_descendingMonomial_eq_pointClass
    hi hv⟩)
  rintro _ ⟨w, rfl⟩
  exact hΔ.mk_descendingMonomial_eq_pointClass hi w.property

variable {k}

/-- *The point class is linearly independent.* A multiple $`a \cdot pt` of the point class vanishes
only for $`a = 0`: the point class is the basis vector of the degree-$`\operatorname{rank} N` part
of the facet ring given by the top vertex. -/
@[simp]
theorem smul_pointClass_eq_zero_iff {a : k} : a • hΔ.pointClass k hi = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  obtain ⟨v, hv, -⟩ := hΔ.existsUnique_card_descendingFacets_eq_finrank hi hx
  let b := hΔ.facetRingHomogeneousBasis k hi hx (Module.finrank ℤ N)
  have hb : (b ⟨v, hv⟩ : FacetRing i u c k) = hΔ.pointClass k hi := by
    rw [coe_facetRingHomogeneousBasis_apply, hΔ.mk_descendingMonomial_eq_pointClass hi hv]
  have h' : a • b ⟨v, hv⟩ = 0 := Subtype.ext (by rw [Submodule.coe_smul, hb, h, Submodule.coe_zero])
  simpa using congrArg (fun z ↦ b.repr z ⟨v, hv⟩) h'

/-- Over a nontrivial ring the point class of a Delzant polytope is nonzero. -/
@[simp]
theorem pointClass_ne_zero [Nontrivial k] : hΔ.pointClass k hi ≠ 0 := fun h ↦
  one_ne_zero ((hΔ.smul_pointClass_eq_zero_iff (k := k) hi).1 (by rw [one_smul, h]))

variable (k) in
include hΔ hi in
/-- Over a nontrivial ring, the degree-$`\operatorname{rank} N` part of the facet ring of a Delzant
polytope has rank one. -/
theorem finrank_facetRingHomogeneousSubmodule_finrank [Nontrivial k] :
    Module.finrank k (facetRingHomogeneousSubmodule i u c k (Module.finrank ℤ N)) = 1 := by
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  rw [hΔ.finrank_facetRingHomogeneousSubmodule_eq_ncard hi hx, ncard_eq_one]
  obtain ⟨v, hv, huniq⟩ := hΔ.existsUnique_card_descendingFacets_eq_finrank hi hx
  exact ⟨v, Set.ext fun w ↦ ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hv⟩⟩

end IsDelzant

end TauCeti.Toric
