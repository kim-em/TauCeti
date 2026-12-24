/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Equiv
public import TauCeti.Geometry.Toric.Delzant.Labeled.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivalent labeled polytopes

In Lerman–Tolman's classification of compact symplectic toric orbifolds, a labeled polytope is
determined by the orbifold only up to three changes of presentation: the facets may be listed in
another order, the moment map may be shifted by a constant, which translates the polytope, and the
torus may be reparametrized, which changes the lattice by an isomorphism. This file shows that the
combinatorial data of a labeled polytope are invariant under all three. A presentation $`(u, c)` in
the lattice $`i`, an additive group homomorphism from $`N` to $`V`
({name}`TauCeti.Toric.facetPolyhedron`) stays rational simple
({name}`TauCeti.Toric.IsRationalSimple`), and the labeled lattice of a point, spanned by the labeled
normals $`m j \cdot u j` of its active facets ({name}`TauCeti.Toric.labeledActiveLattice`), is
carried to the labeled lattice of the corresponding point. Hence the structure groups
$`N / \operatorname{labeledActiveLattice}(i, u, c, m, x)` at corresponding vertices are isomorphic:
equivalent labeled polytopes have the same finite isotropy over corresponding vertices.

* *Facet permutations.* Listing the facets along a surjection $`e : \iota' \to \iota`, with the
  labels $`m \circ e`, does not change the labeled lattice at any point
  ({forward}`TauCeti.Toric.labeledActiveLattice_comp`), and along a bijection the presentation stays
  rational simple ({forward}`TauCeti.Toric.isRationalSimple_comp_equiv_iff`).
* *Translations.* Translating the polytope by $`y` changes the support constants by
  $`\langle y, u j\rangle`; the labeled lattice at $`y + x` is the old one at $`x`
  ({forward}`TauCeti.Toric.labeledActiveLattice_add`), and the presentation stays rational simple
  ({forward}`TauCeti.Toric.isRationalSimple_add_iff`).
* *Lattice maps.* Let $`f`, an additive group homomorphism from $`N` to $`N'`, and $`g`, a
  continuous $`\mathbb{R}`-linear map from $`V` to $`V'`, satisfy $`g(i(n)) = i'(f(n))`. The labeled
  lattice of $`y` for the mapped normals $`f \circ u` is the image under $`f` of the labeled lattice
  of $`y \circ g` ({forward}`TauCeti.Toric.labeledActiveLattice_comp_left`). For an isomorphism $`f`
  this gives the isomorphism of structure groups
  $`N / \operatorname{labeledActiveLattice}(i, u, c, m, y \circ g) \simeq_{+} N' / \operatorname{labeledActiveLattice}(i', f \circ u, c, m, y)`
  ({forward}`TauCeti.Toric.quotientLabeledActiveLatticeAddEquiv`), and when $`g` is an isomorphism
  as well, the presentation $`(f \circ u, c)` is rational simple exactly when $`(u, c)` is
  ({forward}`TauCeti.Toric.isRationalSimple_congr`). This is the action of integral basis changes,
  $`\operatorname{GL}(n, \mathbb{Z})`, on labeled polytopes.

## Main results

* {forward}`TauCeti.Toric.labeledActiveLattice_comp`,
  {forward}`TauCeti.Toric.isRationalSimple_comp_equiv_iff`: relabelling the facets.
* {forward}`TauCeti.Toric.labeledActiveLattice_add`,
  {forward}`TauCeti.Toric.isRationalSimple_add_iff`: translating the polytope.
* {forward}`TauCeti.Toric.labeledActiveLattice_comp_left`,
  {forward}`TauCeti.Toric.isRationalSimple_congr`: transport along a lattice isomorphism.
* {forward}`TauCeti.Toric.quotientLabeledActiveLatticeAddEquiv`,
  {forward}`TauCeti.Toric.card_quotient_labeledActiveLattice_comp_left`: the structure groups at
  corresponding points are isomorphic.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 9.
-/

public section

noncomputable section

open Set

namespace TauCeti.Toric

variable {ι ι' N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N'] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {i : N →+ V} {i' : N' →+ V'}
  {u : ι → N} {c : ι → ℝ} {m : ι → ℕ}

/-! ### Facet permutations -/

section Relabel

/-- Listing the facets along a surjection {lean}`e`, with the labels pulled back along {lean}`e`,
does not change the labeled lattice at any point. -/
theorem labeledActiveLattice_comp {e : ι' → ι} (he : Function.Surjective e)
    (x : StrongDual ℝ V) :
    labeledActiveLattice i (u ∘ e) (c ∘ e) (m ∘ e) x = labeledActiveLattice i u c m x := by
  simp only [labeledActiveLattice_def, activeSet_facetPairing_comp, Function.comp_apply]
  rw [← image_image (fun j ↦ m j • u j) e, image_preimage_eq _ he]

/-- Relabelling the facets along a bijection preserves rational simplicity. -/
theorem IsRationalSimple.comp_equiv (hΔ : IsRationalSimple i u c) (e : ι' ≃ ι) :
    IsRationalSimple i (u ∘ e) (c ∘ e) := by
  refine ⟨isBounded_facetPolyhedron_comp e.surjective hΔ.isBounded, fun x hx ↦ ?_,
    fun j ↦ exists_activeSet_facetPairing_comp_eq_singleton e.injective (hΔ.irredundant (e j)),
    fun j ↦ hΔ.isPrimitive (e j)⟩
  rw [facetPolyhedron_comp e.surjective] at hx
  rw [activeSet_facetPairing_comp, ncard_preimage_of_injective_subset_range e.injective
    (by simp), hΔ.ncard_activeSet x hx]

/-- Relabelling the facets along a bijection does not change whether the presentation is rational
simple. -/
@[simp]
theorem isRationalSimple_comp_equiv_iff (e : ι' ≃ ι) :
    IsRationalSimple i (u ∘ e) (c ∘ e) ↔ IsRationalSimple i u c :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp_equiv e.symm, fun h ↦ h.comp_equiv e⟩

end Relabel

/-! ### Translations -/

section Translation

variable (y : StrongDual ℝ V)

/-- Translating a labeled polytope by {lean}`y` carries the labeled lattice at {lean}`x` to the
labeled lattice at $`y + x`. -/
@[simp]
theorem labeledActiveLattice_add (x : StrongDual ℝ V) :
    labeledActiveLattice i u (fun j ↦ c j + y (i (u j))) m (y + x) =
      labeledActiveLattice i u c m x := by
  rw [labeledActiveLattice_def, labeledActiveLattice_def, activeSet_add]

/-- Translating a rational simple presentation by {lean}`y` gives a rational simple presentation. -/
theorem IsRationalSimple.add (hΔ : IsRationalSimple i u c) :
    IsRationalSimple i u (fun j ↦ c j + y (i (u j))) := by
  refine ⟨isBounded_facetPolyhedron_add y hΔ.isBounded, fun x hx ↦ ?_,
    fun j ↦ exists_activeSet_facetPairing_add_eq_singleton y (hΔ.irredundant j), hΔ.isPrimitive⟩
  rw [← add_neg_cancel_left y x] at hx ⊢
  rw [activeSet_add]
  exact hΔ.ncard_activeSet _ ((add_mem_extremePoints_facetPolyhedron_iff y _).1 hx)

/-- Translating a facet presentation does not change whether it is rational simple. -/
@[simp]
theorem isRationalSimple_add_iff :
    IsRationalSimple i u (fun j ↦ c j + y (i (u j))) ↔ IsRationalSimple i u c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.add y⟩
  -- Translating back by `-y` recovers the original support constants.
  have hc : (fun j ↦ c j + y (i (u j)) + (-y) (i (u j))) = c := by
    ext j
    simp
  simpa only [hc] using h.add (-y)

end Translation

/-! ### Lattice maps -/

section LatticeMap

variable {g : V →L[ℝ] V'}

/-- For a lattice map {lean}`f` and a compatible real-linear map {lean}`g`, the labeled lattice of
{lean}`y` for the mapped normals $`f \circ u` is the image under {lean}`f` of the labeled lattice of
$`y \circ g` for the original normals. -/
theorem labeledActiveLattice_comp_left (f : N →+ N') (hfg : ∀ n, g (i n) = i' (f n))
    (y : StrongDual ℝ V') :
    labeledActiveLattice i' (f ∘ u) c m y =
      (labeledActiveLattice i u c m (y.comp g)).map f.toIntLinearMap := by
  rw [labeledActiveLattice_def, labeledActiveLattice_def, Submodule.map_span,
    activeSet_facetPairing_comp_left (f := ⇑f) hfg, image_image]
  simp

/-- *Structure groups under lattice isomorphisms.* For an isomorphism {lean}`f : N ≃+ N'` of
lattices and a compatible real-linear map {lean}`g`, the structure group of the labeled polytope
$`(u, c, m)` at $`y \circ g` is isomorphic to the structure group of $`(f \circ u, c, m)` at
{lean}`y`, through the map induced by {lean}`f`. -/
def quotientLabeledActiveLatticeAddEquiv (f : N ≃+ N') (hfg : ∀ n, g (i n) = i' (f n))
    (y : StrongDual ℝ V') :
    N ⧸ labeledActiveLattice i u c m (y.comp g) ≃+ N' ⧸ labeledActiveLattice i' (f ∘ u) c m y :=
  (Submodule.Quotient.equiv _ _ f.toIntLinearEquiv
    (labeledActiveLattice_comp_left (f : N →+ N') hfg y).symm).toAddEquiv

/-- The isomorphism of structure groups sends the class of {lean}`n` to the class of {lean}`f n`. -/
@[simp]
theorem quotientLabeledActiveLatticeAddEquiv_mk (f : N ≃+ N') (hfg : ∀ n, g (i n) = i' (f n))
    (y : StrongDual ℝ V') (n : N) :
    quotientLabeledActiveLatticeAddEquiv (u := u) (c := c) (m := m) f hfg y
        (Submodule.Quotient.mk n) = Submodule.Quotient.mk (f n) :=
  (rfl)

/-- The inverse of the isomorphism of structure groups sends the class of {lean}`n'` to the class of
$`f^{-1} n'`. -/
@[simp]
theorem quotientLabeledActiveLatticeAddEquiv_symm_mk (f : N ≃+ N')
    (hfg : ∀ n, g (i n) = i' (f n)) (y : StrongDual ℝ V') (n' : N') :
    (quotientLabeledActiveLatticeAddEquiv (u := u) (c := c) (m := m) f hfg y).symm
        (Submodule.Quotient.mk n') = Submodule.Quotient.mk (f.symm n') :=
  (rfl)

/-- For an isomorphism {lean}`f : N ≃+ N'` of lattices and a compatible real-linear map {lean}`g`,
the structure groups of $`(u, c, m)` at $`y \circ g` and of $`(f \circ u, c, m)` at {lean}`y` have
the same order. -/
theorem card_quotient_labeledActiveLattice_comp_left (f : N ≃+ N')
    (hfg : ∀ n, g (i n) = i' (f n)) (y : StrongDual ℝ V') :
    Nat.card (N' ⧸ labeledActiveLattice i' (f ∘ u) c m y) =
      Nat.card (N ⧸ labeledActiveLattice i u c m (y.comp g)) :=
  (Nat.card_congr (quotientLabeledActiveLatticeAddEquiv f hfg y).toEquiv).symm

end LatticeMap

section LatticeEquiv

variable (g : V ≃L[ℝ] V')

/-- *Rational simple presentations under lattice isomorphisms.* For an isomorphism
{lean}`f : N ≃+ N'` of lattices and a compatible real-linear isomorphism {lean}`g : V ≃L[ℝ] V'`, the
presentation $`(f \circ u, c)` is rational simple when $`(u, c)` is. -/
theorem IsRationalSimple.map (hΔ : IsRationalSimple i u c) (f : N ≃+ N')
    (hfg : ∀ n, g (i n) = i' (f n)) : IsRationalSimple i' (f ∘ u) c := by
  refine ⟨isBounded_facetPolyhedron_comp_left (f := ⇑f) g hfg hΔ.isBounded, fun y hy ↦ ?_,
    fun j ↦ exists_activeSet_facetPairing_comp_left_eq_singleton (f := ⇑f) g hfg
      (hΔ.irredundant j), fun j ↦ (f.toIntLinearEquiv.isPrimitive_iff).2 (hΔ.isPrimitive j)⟩
  rw [activeSet_facetPairing_comp_left (f := ⇑f) (g := (g : V →L[ℝ] V')) hfg,
    hΔ.ncard_activeSet _ ((comp_mem_extremePoints_facetPolyhedron_iff (f := ⇑f) g hfg).2 hy),
    f.toIntLinearEquiv.finrank_eq]

/-- For an isomorphism {lean}`f : N ≃+ N'` of lattices and a compatible real-linear isomorphism
{lean}`g : V ≃L[ℝ] V'`, the presentation $`(u, c)` is rational simple exactly when $`(f \circ u, c)`
is. -/
theorem isRationalSimple_congr (f : N ≃+ N') (hfg : ∀ n, g (i n) = i' (f n)) :
    IsRationalSimple i u c ↔ IsRationalSimple i' (f ∘ u) c := by
  refine ⟨fun h ↦ h.map g f hfg, fun h ↦ ?_⟩
  have hfg' : ∀ n, g.symm (i' n) = i (f.symm n) := fun n ↦ by
    rw [g.symm_apply_eq, hfg, AddEquiv.apply_symm_apply]
  have := h.map g.symm f.symm hfg'
  rwa [← Function.comp_assoc, AddEquiv.symm_comp_self, Function.id_comp] at this

end LatticeEquiv

end TauCeti.Toric
