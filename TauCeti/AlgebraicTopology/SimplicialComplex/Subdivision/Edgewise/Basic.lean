/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Preorder.Chain
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import Mathlib.Data.Fintype.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Edgewise subdivision of ordered simplicial complexes

The $`k`-th _edgewise subdivision_ of a simplicial complex $`K` whose vertices are linearly ordered
cuts every simplex of $`K` into small simplices by the hyperplanes on which a sum of barycentric
coordinates at consecutive vertices, for the vertex order, is a multiple of $`1 / k`. Its vertices
are the points whose barycentric coordinates are multiples of $`1 / k`. Such a point is an average
of $`k` vertices of $`K`, which we record as a monotone $`k`-tuple $`u` of vertices; its coordinate
at a vertex $`v` is the number of entries $`u(l) = v`, divided by $`k`.

A nonempty finite set of such tuples spans a simplex when the tuples have all their entries in a
common face of $`K`, form a chain $`u^0 \le u^1 \le \cdots \le u^m` for the coordinatewise order,
and interleave:
$`u^0 0 \le u^1 0 \le \cdots \le u^m 0 \le u^0 1 \le u^1 1 \le \cdots \le u^m (k - 1)`. Given the
chain condition, the interleaving says exactly that every entry of every tuple is at most every
later entry of every tuple of the face. This is Segal's edgewise subdivision; on a single simplex it
is Freudenthal's triangulation. The face condition only involves the vertex order of $`K`, which
restricts to every face, so the subdivisions of the simplices of $`K` fit together along their
common faces.

Unlike iterated barycentric subdivisions, whose simplices become arbitrarily thin, all simplices of
the edgewise subdivisions of a simplex fall into finitely many shapes up to translation and scaling
by $`1 / k`; their uniform fatness is proved in
{module -checked}`TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Fatness`. This is
what Whitehead's secant approximation of smooth triangulations needs from a subdivision.

The canonical map from the realization of the edgewise subdivision to the realization of $`K`,
sending each vertex $`u` to the point {forward_lean (ns := TauCeti)}`edgewisePoint u`, is
constructed in
{module -checked}`TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Realization`.

## Main definitions

* {forward}`TauCeti.PreAbstractSimplicialComplex.EdgewiseVertex` of $`K` and $`k`: the monotone
  $`k`-tuples of vertices of $`K` whose entries span a face of $`K`.
* {forward_lean (ns := TauCeti)}`PreAbstractSimplicialComplex.edgewiseSubdivision K k`:
  the $`k`-th edgewise subdivision.
* {forward_lean}`TauCeti.edgewisePoint u`: the point, in barycentric coordinates, at which the
  subdivision places the vertex $`u`.

## Main results

* {forward}`PreAbstractSimplicialComplex.mem_edgewiseSubdivision_iff`: the face criterion.
* {forward}`PreAbstractSimplicialComplex.finite_edgewiseVertex_entries_subset`: only finitely many
  vertices have all their entries in a given finite set.
* {forward}`PreAbstractSimplicialComplex.EdgewiseVertex.ne_zero`: the edgewise subdivision has a
  vertex only for $`k \ne 0`.
* {forward}`PreAbstractSimplicialComplex.le_or_le_of_mem_edgewiseSubdivision`,
  {forward}`PreAbstractSimplicialComplex.lt_or_eq_or_lt_of_mem_edgewiseSubdivision` and
  {forward}`PreAbstractSimplicialComplex.le_of_lt_of_mem_edgewiseSubdivision`: the vertices of a
  face are comparable and interleave.
* {forward}`PreAbstractSimplicialComplex.card_filter_le_card_filter_add_one_of_mem_edgewiseSubdivision`:
  the numbers of entries of two vertices of a face in a lower set differ by at most one.
* {forward}`TauCeti.linearCombination_edgewisePoint`: a combination of the coordinates of the point
  of a tuple is the average of its coefficients over the entries.
* {forward}`TauCeti.support_edgewisePoint`: the point of a tuple is supported on its entries.
* {forward}`TauCeti.edgewisePoint_mem_convexHull`: a tuple with entries in $`\sigma` is placed in
  the closed simplex spanned by $`\sigma`.

## References

* H. Freudenthal, _Simplizialzerlegungen von beschränkter Flachheit_, Ann. of Math. 43 (1942),
  580–582.
* G. Segal, _Configuration-spaces and iterated loop-spaces_, Invent. Math. 21 (1973), 213–221,
  Appendix 1.
* H. Edelsbrunner, D. R. Grayson, _Edgewise subdivision of a simplex_, Discrete Comput. Geom. 24
  (2000), 707–719.
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [LinearOrder ι]

/-- The vertices of the {lean}`k`-th edgewise subdivision of {lean}`K`: the monotone
{lean}`k`-tuples of vertices of {lean}`K` whose entries form a face of {lean}`K`. The tuple $`u`
stands for the average of the vertices $`u 0, \ldots, u (k - 1)`. -/
abbrev EdgewiseVertex (K : PreAbstractSimplicialComplex ι) (k : ℕ) : Type _ :=
  {u : Fin k → ι // Monotone u ∧ univ.image u ∈ K}

/-- The {lean}`k`-th *edgewise subdivision* of {lean}`K`. A nonempty finite set of vertices is a
face when the entries of its tuples together form a face of {lean}`K`, it is a chain for the
coordinatewise order, and every entry of every tuple is at most every later entry of every tuple. -/
def edgewiseSubdivision (K : PreAbstractSimplicialComplex ι) (k : ℕ) :
    AbstractSimplicialComplex (K.EdgewiseVertex k) where
  faces := {ρ | ρ.Nonempty ∧ ρ.biUnion (fun u => univ.image u.val) ∈ K ∧
    IsChain (· ≤ ·) (ρ : Set (K.EdgewiseVertex k)) ∧
    ∀ u ∈ ρ, ∀ w ∈ ρ, ∀ j j' : Fin k, j < j' → u.val j ≤ w.val j'}
  isRelLowerSet_faces := by
    rintro ρ ⟨hne, hK, hchain, hcross⟩
    refine ⟨hne, fun τ hτρ hτ => ⟨hτ, ?_, hchain.mono (coe_subset.mpr hτρ),
      fun u hu w hw => hcross u (hτρ hu) w (hτρ hw)⟩⟩
    -- The entries of any vertex of `τ` already form a nonempty face of `K`.
    obtain ⟨u, hu⟩ := hτ
    refine (K.isRelLowerSet_faces hK).2 (biUnion_subset_biUnion_of_subset_left _ hτρ) ?_
    exact ((K.isRelLowerSet_faces u.property.2).1).mono (subset_biUnion_of_mem _ hu)
  singleton_mem u := by
    refine ⟨singleton_nonempty u, by simpa using u.property.2, Set.Subsingleton.isChain (by simp),
      ?_⟩
    simp only [mem_singleton]
    intro a ha b hb j j' hjj'
    rw [ha, hb]
    exact u.property.1 hjj'.le

/-- Only finitely many vertices of an edgewise subdivision have all their entries in a given
finite set of original vertices. -/
theorem finite_edgewiseVertex_entries_subset (K : PreAbstractSimplicialComplex ι) (k : ℕ)
    (σ : Finset ι) :
    {u : K.EdgewiseVertex k | ∀ l, u.val l ∈ σ}.Finite := by
  exact (Set.Finite.pi' fun _ : Fin k => σ.finite_toSet).preimage Subtype.val_injective.injOn

variable {K : PreAbstractSimplicialComplex ι} {k : ℕ} {ρ : Finset (K.EdgewiseVertex k)}
  {u w : K.EdgewiseVertex k}

/-- A complex has a vertex in its {lean}`k`-th edgewise subdivision only if $`k \ne 0`, since the
entries of a vertex form a nonempty face. -/
theorem EdgewiseVertex.ne_zero (u : K.EdgewiseVertex k) : k ≠ 0 := by
  rintro rfl
  simpa using K.isRelLowerSet_faces.prop_of_mem u.property.2

/-- A finite set of vertices is a face of the edgewise subdivision exactly when it is nonempty,
the entries of its tuples form a face of {lean}`K`, it is a chain for the coordinatewise order, and
every entry of every tuple is at most every later entry of every tuple. -/
@[simp]
theorem mem_edgewiseSubdivision_iff :
    ρ ∈ K.edgewiseSubdivision k ↔ ρ.Nonempty ∧ ρ.biUnion (fun u => univ.image u.val) ∈ K ∧
      IsChain (· ≤ ·) (ρ : Set (K.EdgewiseVertex k)) ∧
      ∀ u ∈ ρ, ∀ w ∈ ρ, ∀ j j' : Fin k, j < j' → u.val j ≤ w.val j' :=
  Iff.rfl

/-- The entries of the vertices of a face of the edgewise subdivision form a face of {lean}`K`. -/
theorem biUnion_image_mem_of_mem_edgewiseSubdivision (hρ : ρ ∈ K.edgewiseSubdivision k) :
    ρ.biUnion (fun u => univ.image u.val) ∈ K :=
  (mem_edgewiseSubdivision_iff.mp hρ).2.1

/-- Two vertices of a face of the edgewise subdivision are comparable coordinatewise. -/
theorem le_or_le_of_mem_edgewiseSubdivision (hρ : ρ ∈ K.edgewiseSubdivision k) (hu : u ∈ ρ)
    (hw : w ∈ ρ) : u ≤ w ∨ w ≤ u :=
  (mem_edgewiseSubdivision_iff.mp hρ).2.2.1.total (mem_coe.mpr hu) (mem_coe.mpr hw)

/-- Two vertices of a face of the edgewise subdivision are comparable coordinatewise: one is
strictly below the other, or they are equal. -/
theorem lt_or_eq_or_lt_of_mem_edgewiseSubdivision (hρ : ρ ∈ K.edgewiseSubdivision k) (hu : u ∈ ρ)
    (hw : w ∈ ρ) : u < w ∨ u = w ∨ w < u := by
  rcases le_or_le_of_mem_edgewiseSubdivision hρ hu hw with h | h
  · exact h.lt_or_eq.imp_right Or.inl
  · exact Or.inr (h.lt_or_eq.symm.imp Eq.symm id)

/-- In a face of the edgewise subdivision, every entry of every vertex is at most every later
entry of every vertex. -/
theorem le_of_lt_of_mem_edgewiseSubdivision (hρ : ρ ∈ K.edgewiseSubdivision k) (hu : u ∈ ρ)
    (hw : w ∈ ρ) {j j' : Fin k} (hjj' : j < j') : u.val j ≤ w.val j' :=
  (mem_edgewiseSubdivision_iff.mp hρ).2.2.2 u hu w hw j j' hjj'

/-- In a face of the edgewise subdivision, the number of entries of a vertex {lean}`u` in a lower
set exceeds that of any other vertex {lean}`w` by at most one. -/
theorem card_filter_le_card_filter_add_one_of_mem_edgewiseSubdivision
    (hρ : ρ ∈ K.edgewiseSubdivision k)
    (hu : u ∈ ρ) (hw : w ∈ ρ) {p : ι → Prop} [DecidablePred p] (hp : Antitone p) :
    #{l | p (u.val l)} ≤ #{l | p (w.val l)} + 1 := by
  cases k with
  | zero => simp
  | succ m =>
    -- Drop the first entry of `u`; the `l + 1`-st entry of `u` dominates the `l`-th of `w`.
    rw [Fin.card_filter_univ_succ']
    have h₁ : #{l : Fin m | p (u.val l.succ)} ≤ #{l : Fin m | p (w.val l.castSucc)} :=
      card_le_card (monotone_filter_right _ fun l _ hl =>
        hp (le_of_lt_of_mem_edgewiseSubdivision hρ hw hu (Fin.castSucc_lt_succ (i := l))) hl)
    have h₂ : #{l : Fin m | p (w.val l.castSucc)} ≤ #{l | p (w.val l)} :=
      card_le_card_of_injOn Fin.castSucc (fun l hl => by simpa using hl)
        (Fin.castSucc_injective m).injOn
    split_ifs <;> omega

end PreAbstractSimplicialComplex

namespace TauCeti

variable {ι : Type*} {k : ℕ}

/-- The point at which the edgewise subdivision places the tuple {lean}`u : Fin k → ι`: the average
of the vertices $`u 0, \ldots, u (k - 1)`, in barycentric coordinates. Its coordinate at $`i` is the
number of entries $`u(l) = i`, divided by {lean}`k`. -/
noncomputable def edgewisePoint (u : Fin k → ι) : ι →₀ ℝ :=
  (k : ℝ)⁻¹ • ∑ l, Finsupp.single (u l) 1

/-- The combination with coefficients {lean}`g` of the coordinates of {lean}`edgewisePoint u` is the
average of {lean}`g` over the entries of {lean}`u`. -/
theorem linearCombination_edgewisePoint (g : ι → ℝ) (u : Fin k → ι) :
    Finsupp.linearCombination ℝ g (edgewisePoint u) = (k : ℝ)⁻¹ * ∑ l, g (u l) := by
  simp [edgewisePoint, map_sum, Finsupp.linearCombination_single]

/-- The coordinate of {lean}`edgewisePoint u` at {lean}`i` is the proportion of entries of {lean}`u`
equal to {lean}`i`. -/
theorem edgewisePoint_apply [DecidableEq ι] (u : Fin k → ι) (i : ι) :
    edgewisePoint u i = (k : ℝ)⁻¹ * #{l | u l = i} := by
  simp [edgewisePoint, Finsupp.single_apply, eq_comm]

/-- The coordinates of {lean}`edgewisePoint u` that are nonzero are those at the entries of
{lean}`u`. -/
@[simp]
theorem support_edgewisePoint [DecidableEq ι] (u : Fin k → ι) :
    (edgewisePoint u).support = univ.image u := by
  ext i
  rw [Finsupp.mem_support_iff, edgewisePoint_apply, mem_image]
  simp only [mem_univ, true_and]
  constructor
  · intro h
    by_contra! hi
    simp [hi] at h
  · rintro ⟨l, rfl⟩
    have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos l).ne'
    exact mul_ne_zero (inv_ne_zero hk)
      (Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨l, mem_filter.mpr ⟨mem_univ l, rfl⟩⟩))

/-- A tuple of positive length with entries in {lean}`σ` is placed in the closed simplex spanned by
{lean}`σ`. -/
theorem edgewisePoint_mem_convexHull (hk : k ≠ 0) {u : Fin k → ι} {σ : Finset ι}
    (hu : ∀ l, u l ∈ σ) :
    edgewisePoint u ∈ convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set ι)) := by
  rw [edgewisePoint, Finset.smul_sum]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_
    fun l _ => subset_convexHull ℝ _ (Set.mem_image_of_mem _ (mem_coe.mpr (hu l)))
  simp [hk]

end TauCeti
