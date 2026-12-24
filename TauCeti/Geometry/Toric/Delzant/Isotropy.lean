/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Geometry.Toric.Delzant.Free
public import TauCeti.Geometry.Toric.Delzant.Labeled.Basic

import TauCeti.Algebra.AddCircle
import TauCeti.LinearAlgebra.LinearIndependent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Isotropy groups of labelled Delzant presentations

Let $`i`, an additive group homomorphism from $`N` to $`V`, be an integral lattice and $`(u, c)` the
facet presentation of a polytope
$`\Delta = \{y \in V^* \mid c(j) \le \langle y, u(j) \rangle \text{ for every } j\}`, and attach a
positive integer label $`m(j)` to each facet. In the sense of Lerman and Tolman, the labelled
polytope $`(\Delta, m)` describes the toric orbifold obtained from Delzant's construction for the
labelled normals $`m j \cdot u j` and support constants $`m(j) \cdot c(j)`: the quotient of the zero
level $`Z_m \subseteq \mathbb{C}^{\iota}` ({name}`TauCeti.Toric.delzantLevel`) by the kernel torus
$`N_m \subseteq (\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` of {name}`TauCeti.Toric.facetTorusHom`. In
this construction the local group at the orbit of $`x \in Z_m` is the isotropy group of $`N_m` at
$`x`, the subgroup $`N_m \sqcap \operatorname{Stab}(x)` of $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}`.
The labelled presentation describes the same polytope with the same active facets
({name}`TauCeti.Toric.facetPolyhedron_nsmul`, {name}`TauCeti.Toric.activeSet_nsmul`), and this file
computes these isotropy groups, first when the normals active at the image of $`x` are part of a
lattice basis, as they are at every point of a Delzant polytope, and then when they are only
linearly independent, as at every point of a rational simple polytope.

Let $`x` lie over $`y \in \Delta` and let $`A` be the set of facets active at $`y`.

* *Lattice bases.* If the normals in $`A` are part of a lattice basis, an angle $`\theta` lies in
  $`N_m` and fixes $`x` exactly when $`\theta j = 0` off $`A` and $`m j \cdot \theta j = 0` on $`A`
  ({forward}`TauCeti.Toric.mem_ker_facetTorusHom_nsmul_inf_stabilizer_iff`). So the isotropy group
  is the product over the active facets of the cyclic groups of order $`m(j)`: restriction to $`A`
  is an isomorphism onto $`\prod_{j \in A} (\mathbb{R} / 2\pi\mathbb{Z})[m(j)]`
  ({forward}`TauCeti.Toric.labelledIsotropyAddEquiv`), and the isotropy group has
  $`\prod_{j \in A} m j` elements
  ({forward}`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer`). Over the interior of
  $`\Delta` the product is empty and the isotropy group is trivial.
* *Independent normals.* If the normals in $`A` are only linearly independent, the isotropy group is
  the quotient $`S / L` of the saturation $`S` of the active normals
  ({name}`TauCeti.Toric.facetSaturation`), the lattice vectors in their real span, by the labelled
  lattice $`L` of $`y` ({name}`TauCeti.Toric.labeledActiveLattice`), spanned by the active labelled
  normals: a vector $`n \in S`, with $`n = \Sigma_{j \in A} t_j m j \cdot u j` over the reals, gives
  the angles $`[2\pi t_j]` ({name}`TauCeti.Toric.facetSaturationQuotientAddEquiv`). So its order is
  the index of $`L` in $`S`
  ({forward}`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_eq_relIndex`). Over a
  vertex the active normals span $`V`, $`S` is the whole lattice, and the isotropy group has the
  order of $`N / L`
  ({forward}`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_span_eq_top`), the
  structure group of the vertex in Lerman–Tolman's correspondence. Its order is the product of the
  active labels times the index of the vertex cone lattice
  ({name}`TauCeti.Toric.card_quotient_labeledActiveLattice`), so it can be nontrivial even when
  every label is one.
* *Facets.* Over a point lying on the single facet $`j`, whose normal $`u(j)` is primitive, the
  saturation is $`\mathbb{Z} u j` and the isotropy group is cyclic of order $`m(j)`
  ({forward}`TauCeti.Toric.isAddCyclic_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton`,
  {forward}`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton`).
* *Labelled rational simple polytopes.* For a rational simple polytope
  ({name}`TauCeti.Toric.IsRationalSimple`), the isotropy group over a vertex $`y` has the order of
  $`N / L`
  ({forward}`TauCeti.Toric.IsRationalSimple.natCard_ker_facetTorusHom_nsmul_inf_stabilizer`), and
  every point of the level has finite isotropy
  ({forward}`TauCeti.Toric.IsRationalSimple.finite_ker_facetTorusHom_nsmul_inf_stabilizer`): the
  facets active at its image are active at a vertex, whose isotropy group contains it. Every facet
  $`j` contains a point lying on no other facet, and the label $`m(j)` is the order of the isotropy
  group at a point of the level over it
  ({forward}`TauCeti.Toric.IsRationalSimple.exists_natCard_ker_facetTorusHom_nsmul_inf_stabilizer_eq`).
  So the labels can be read off from the isotropy groups over their facets and the finite
  stabilizers are not erased; Delzant polytopes are rational simple
  ({name}`TauCeti.Toric.IsDelzant.isRationalSimple`), for which this refines
  {name}`TauCeti.Toric.IsDelzant.forall_eq_zero_of_vadd_eq_self_nsmul_iff`.

## Main results

* {forward}`TauCeti.Toric.mem_ker_facetTorusHom_nsmul_inf_stabilizer_iff`: the isotropy group of the
  labelled kernel torus when the active normals are part of a lattice basis.
* {forward}`TauCeti.Toric.labelledIsotropyAddEquiv`: its isomorphism with
  $`\prod_{j \in A} (\mathbb{R} / 2\pi\mathbb{Z})[m(j)]`.
* {forward}`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer`: its order
  $`\prod_{j \in A} m j`.
* {forward}`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_eq_relIndex`: for linearly
  independent active normals, its order is the index of the labelled lattice in the saturation.
* {forward}`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_span_eq_top`: over a
  simple vertex, its order is that of $`N / L`, with $`L` the labelled lattice
  {name}`TauCeti.Toric.labeledActiveLattice`.
* {forward}`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton`,
  {forward}`TauCeti.Toric.isAddCyclic_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton`:
  over a point of a single facet with primitive normal, it is cyclic of the order of the label.
* {forward}`TauCeti.Toric.IsRationalSimple.natCard_ker_facetTorusHom_nsmul_inf_stabilizer`,
  {forward}`TauCeti.Toric.IsRationalSimple.finite_ker_facetTorusHom_nsmul_inf_stabilizer`,
  {forward}`TauCeti.Toric.IsRationalSimple.exists_natCard_ker_facetTorusHom_nsmul_inf_stabilizer_eq`:
  for a labelled rational simple polytope, the isotropy groups over vertices, their finiteness, and
  the labels as facet isotropy orders.

## References

* E. Lerman, S. Tolman, _Hamiltonian torus actions on symplectic orbifolds and toric varieties_,
  Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Sections 5 and 8.
* T. Delzant, _Hamiltoniens périodiques et images convexes de l'application moment_,
  Bull. Soc. Math. France 116 (1988), 315–339.
-/

public section

noncomputable section

open Set Real AddSubgroup

namespace TauCeti.Toric

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} {m : ι → ℕ}
  {x : delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j)} {y : StrongDual ℝ V}

/-! ### The isotropy group over a point -/

/-- *Isotropy of a labelled kernel torus.* Let {lean}`x` be a point of the level of the labelled
normals $`m j \cdot u j`, with moment value over {lean}`y`, and suppose that the normals of the
facets active at {lean}`y` are part of a lattice basis. An angle {lean}`θ` lies in the labelled
kernel torus and fixes {lean}`x` exactly when $`\theta j = 0` for every facet $`j` not active at
{lean}`y` and $`m j \cdot \theta j = 0` for every facet $`j` active at {lean}`y`. -/
theorem mem_ker_facetTorusHom_nsmul_inf_stabilizer_iff (hi : IsIntegralLattice i)
    (hm : ∀ j, m j ≠ 0)
    (hy : ∀ j, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
      (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 + m j * c j = y (i (m j • u j)))
    {s : Set ι} (hys : activeSet (facetPairing i u) c y ⊆ s)
    (hs : ∃ b : Module.Basis s ℤ N, ∀ j, b j = u j) {θ : ι → AddCircle (2 * π)} :
    θ ∈ (facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
        AddAction.stabilizer (ι → AddCircle (2 * π)) x ↔
      (∀ j ∉ activeSet (facetPairing i u) c y, θ j = 0) ∧
        ∀ j ∈ activeSet (facetPairing i u) c y, m j • θ j = 0 := by
  rw [mem_inf, AddAction.mem_stabilizer_iff, vadd_eq_self_iff_of_forall_eq hy, activeSet_nsmul hm]
  refine and_comm.trans (and_congr_right fun h0 ↦ ?_)
  rw [mem_ker_facetTorusHom_nsmul_iff hi hs m fun j hj ↦ h0 j fun h ↦ hj (hys h)]
  refine ⟨fun h j _ ↦ h j, fun h j ↦ ?_⟩
  by_cases hj : j ∈ activeSet (facetPairing i u) c y
  · exact h j hj
  · rw [h0 j hj, smul_zero]

open Classical in
/-- *The isotropy group of a labelled kernel torus is a product of cyclic groups.* Let {lean}`x` be
a point of the level of the labelled normals $`m j \cdot u j`, with moment value over {lean}`y`, and
suppose that the normals of the facets active at {lean}`y` are part of a lattice basis. Restricting
angles to the facets active at {lean}`y` identifies the isotropy group of the labelled kernel torus
at {lean}`x` with the product over these facets $`j` of the $`m(j)`-torsion of the circle
$`\mathbb{R} / 2\pi\mathbb{Z}`.
-/
def labelledIsotropyAddEquiv (hi : IsIntegralLattice i) (hm : ∀ j, m j ≠ 0)
    (hy : ∀ j, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
      (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 + m j * c j = y (i (m j • u j)))
    {s : Set ι} (hys : activeSet (facetPairing i u) c y ⊆ s)
    (hs : ∃ b : Module.Basis s ℤ N, ∀ j, b j = u j) :
    ((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
        AddAction.stabilizer (ι → AddCircle (2 * π)) x : AddSubgroup (ι → AddCircle (2 * π))) ≃+
      ∀ j : activeSet (facetPairing i u) c y, (AddCircle (2 * π))[(m j : ℤ)] where
  toFun θ j := ⟨(θ : ι → AddCircle (2 * π)) j, torsionBy.nsmul_iff.2
    (((mem_ker_facetTorusHom_nsmul_inf_stabilizer_iff hi hm hy hys hs).1 θ.property).2 j
      j.property)⟩
  invFun φ := ⟨fun j ↦ if h : j ∈ activeSet (facetPairing i u) c y then φ ⟨j, h⟩ else 0,
    (mem_ker_facetTorusHom_nsmul_inf_stabilizer_iff hi hm hy hys hs).2
      ⟨fun j hj ↦ dite_eq_right hj, fun j hj ↦ by
        rw [dite_eq_left hj]
        exact torsionBy.nsmul_iff.1 (φ ⟨j, hj⟩).property⟩⟩
  left_inv θ := Subtype.ext <| funext fun j ↦ by
    by_cases hj : j ∈ activeSet (facetPairing i u) c y
    · simp [hj]
    · simp only [hj, dite_false]
      exact (((mem_ker_facetTorusHom_nsmul_inf_stabilizer_iff hi hm hy hys hs).1
        θ.property).1 j hj).symm
  right_inv φ := funext fun j ↦ Subtype.ext (by simp [j.property])
  map_add' _ _ := (rfl)

/-- The isomorphism {name}`TauCeti.Toric.labelledIsotropyAddEquiv` restricts angles to the facets
active over {lean}`x`. -/
@[simp]
theorem coe_labelledIsotropyAddEquiv_apply (hi : IsIntegralLattice i) (hm : ∀ j, m j ≠ 0)
    (hy : ∀ j, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
      (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 + m j * c j = y (i (m j • u j)))
    {s : Set ι} (hys : activeSet (facetPairing i u) c y ⊆ s)
    (hs : ∃ b : Module.Basis s ℤ N, ∀ j, b j = u j)
    (θ : ((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
      AddAction.stabilizer (ι → AddCircle (2 * π)) x : AddSubgroup (ι → AddCircle (2 * π))))
    (j : activeSet (facetPairing i u) c y) :
    (labelledIsotropyAddEquiv hi hm hy hys hs θ j : AddCircle (2 * π)) =
      (θ : ι → AddCircle (2 * π)) j :=
  (rfl)

/-- The inverse of {name}`TauCeti.Toric.labelledIsotropyAddEquiv` extends angles on the facets
active over {lean}`x` by zero. -/
theorem coe_labelledIsotropyAddEquiv_symm_apply_of_mem (hi : IsIntegralLattice i)
    (hm : ∀ j, m j ≠ 0)
    (hy : ∀ j, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
      (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 + m j * c j = y (i (m j • u j)))
    {s : Set ι} (hys : activeSet (facetPairing i u) c y ⊆ s)
    (hs : ∃ b : Module.Basis s ℤ N, ∀ j, b j = u j)
    (φ : ∀ j : activeSet (facetPairing i u) c y, (AddCircle (2 * π))[(m j : ℤ)]) {j : ι}
    (hj : j ∈ activeSet (facetPairing i u) c y) :
    ((labelledIsotropyAddEquiv hi hm hy hys hs).symm φ : ι → AddCircle (2 * π)) j = φ ⟨j, hj⟩ :=
  dite_eq_left hj

/-- The inverse of {name}`TauCeti.Toric.labelledIsotropyAddEquiv` vanishes on the facets not active
over {lean}`x`. -/
theorem coe_labelledIsotropyAddEquiv_symm_apply_of_notMem (hi : IsIntegralLattice i)
    (hm : ∀ j, m j ≠ 0)
    (hy : ∀ j, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
      (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 + m j * c j = y (i (m j • u j)))
    {s : Set ι} (hys : activeSet (facetPairing i u) c y ⊆ s)
    (hs : ∃ b : Module.Basis s ℤ N, ∀ j, b j = u j)
    (φ : ∀ j : activeSet (facetPairing i u) c y, (AddCircle (2 * π))[(m j : ℤ)]) {j : ι}
    (hj : j ∉ activeSet (facetPairing i u) c y) :
    ((labelledIsotropyAddEquiv hi hm hy hys hs).symm φ : ι → AddCircle (2 * π)) j = 0 :=
  dite_eq_right hj

/-- *The order of the isotropy group of a labelled kernel torus.* Let {lean}`x` be a point of the
level of the labelled normals $`m j \cdot u j`, with moment value over {lean}`y`, and suppose that
the normals of the facets active at {lean}`y` are part of a lattice basis. The isotropy group of the
labelled kernel torus at {lean}`x` has $`\prod m(j)` elements, the product over the facets $`j`
active at {lean}`y`. -/
theorem natCard_ker_facetTorusHom_nsmul_inf_stabilizer (hi : IsIntegralLattice i)
    (hm : ∀ j, m j ≠ 0)
    (hy : ∀ j, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
      (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 + m j * c j = y (i (m j • u j)))
    {s : Set ι} (hys : activeSet (facetPairing i u) c y ⊆ s)
    (hs : ∃ b : Module.Basis s ℤ N, ∀ j, b j = u j) :
    Nat.card ((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
        AddAction.stabilizer (ι → AddCircle (2 * π)) x : AddSubgroup (ι → AddCircle (2 * π))) =
      ∏ᶠ j ∈ activeSet (facetPairing i u) c y, m j := by
  classical
  have : NeZero (2 * π) := ⟨two_pi_pos.ne'⟩
  rw [Nat.card_congr (labelledIsotropyAddEquiv hi hm hy hys hs).toEquiv, Nat.card_pi,
    ← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype]
  exact Finset.prod_congr rfl fun j _ ↦ AddCircle.natCard_torsionBy _

/-! ### Isotropy at points with independent active normals -/

/-- The labelled kernel torus over a set {lean}`s` of facets with independent normals has as many
elements as the index of the sublattice spanned by the labelled normals in {lean}`s` in the
saturation of the normals. -/
private theorem natCard_ker_facetTorusHom_nsmul_inf_pi_eq_relIndex (hi : Function.Injective i)
    (hm : ∀ j, m j ≠ 0) {s : Set ι} (hs : LinearIndepOn ℝ (fun j ↦ i (u j)) s) :
    Nat.card ((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
        AddSubgroup.pi sᶜ (fun _ ↦ ⊥) : AddSubgroup (ι → AddCircle (2 * π))) =
      (Submodule.span ℤ ((fun j ↦ m j • u j) '' s)).toAddSubgroup.relIndex
        (facetSaturation i u s) := by
  rw [natCard_ker_facetTorusHom_inf_pi_eq_relIndex
    (by simpa only [map_nsmul] using hs.nsmul fun j _ ↦ hm j) two_pi_pos.ne' hi,
    facetSaturation_nsmul fun j _ ↦ hm j]

/-- *Isotropy as a relative index.* Let {lean}`x` be a point of the level of the labelled normals
$`m j \cdot u j`, with moment value over {lean}`y`, and suppose that the images of the normals of
the facets active at {lean}`y` are linearly independent. The isotropy group of the labelled kernel
torus at {lean}`x` has as many elements as the index of the labelled lattice
{name}`TauCeti.Toric.labeledActiveLattice` of {lean}`y` in the saturation of the active normals, the
lattice vectors in their real span ($`0` when this index is infinite). -/
theorem natCard_ker_facetTorusHom_nsmul_inf_stabilizer_eq_relIndex (hi : Function.Injective i)
    (hm : ∀ j, m j ≠ 0)
    (hy : ∀ j, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
      (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 + m j * c j = y (i (m j • u j)))
    (hA : LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y)) :
    Nat.card ((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
        AddAction.stabilizer (ι → AddCircle (2 * π)) x : AddSubgroup (ι → AddCircle (2 * π))) =
      (labeledActiveLattice i u c m y).toAddSubgroup.relIndex
        (facetSaturation i u (activeSet (facetPairing i u) c y)) := by
  rw [stabilizer_eq_pi_of_forall_eq hy, activeSet_nsmul hm,
    natCard_ker_facetTorusHom_nsmul_inf_pi_eq_relIndex hi hm hA, labeledActiveLattice_def]

/-- The labelled kernel torus over a set {lean}`s` of facets whose normals are linearly independent
and span {lean}`V` has as many elements as the quotient of the lattice by the sublattice spanned by
the labelled normals in {lean}`s`. -/
private theorem natCard_ker_facetTorusHom_nsmul_inf_pi_of_span_eq_top (hi : Function.Injective i)
    (hm : ∀ j, m j ≠ 0) {s : Set ι} (hs : LinearIndepOn ℝ (fun j ↦ i (u j)) s)
    (hspan : Submodule.span ℝ ((fun j ↦ i (u j)) '' s) = ⊤) :
    Nat.card ((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
        AddSubgroup.pi sᶜ (fun _ ↦ ⊥) : AddSubgroup (ι → AddCircle (2 * π))) =
      Nat.card (N ⧸ Submodule.span ℤ ((fun j ↦ m j • u j) '' s)) := by
  rw [natCard_ker_facetTorusHom_nsmul_inf_pi_eq_relIndex hi hm hs, facetSaturation_eq_top hspan,
    AddSubgroup.relIndex_top_right]
  -- `N ⧸ p` for a submodule `p` is by definition the quotient group `N ⧸ p.toAddSubgroup`.
  rfl

/-- *Isotropy over a simple vertex.* Let {lean}`x` be a point of the level of the labelled normals
$`m j \cdot u j`, with moment value over {lean}`y`, and suppose that the images of the normals of
the facets active at {lean}`y` are linearly independent and span {lean}`V`, as at a vertex of a
simple polytope. The isotropy group of the labelled kernel torus at {lean}`x` has as many elements
as the quotient of the lattice by the labelled lattice {name}`TauCeti.Toric.labeledActiveLattice` of
{lean}`y` ($`0` when this quotient is infinite). -/
theorem natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_span_eq_top
    (hi : Function.Injective i) (hm : ∀ j, m j ≠ 0)
    (hy : ∀ j, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
      (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 + m j * c j = y (i (m j • u j)))
    (hA : LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y))
    (hspan : Submodule.span ℝ ((fun j ↦ i (u j)) '' activeSet (facetPairing i u) c y) = ⊤) :
    Nat.card ((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
        AddAction.stabilizer (ι → AddCircle (2 * π)) x : AddSubgroup (ι → AddCircle (2 * π))) =
      Nat.card (N ⧸ labeledActiveLattice i u c m y) := by
  rw [stabilizer_eq_pi_of_forall_eq hy, activeSet_nsmul hm,
    natCard_ker_facetTorusHom_nsmul_inf_pi_of_span_eq_top hi hm hA hspan, labeledActiveLattice_def]

/-! ### Facets and labels -/

omit [Fintype ι] in
/-- The image of a primitive normal is linearly independent over $`\mathbb{R}`. -/
private theorem linearIndepOn_singleton_of_isPrimitive (hi : Function.Injective i) {j : ι}
    (hj : IsPrimitive (u j)) : LinearIndepOn ℝ (fun j ↦ i (u j)) {j} :=
  LinearIndepOn.singleton ((map_ne_zero_iff i hi).2 hj.ne_zero)

/-- *Over a facet the isotropy group has the order of its label.* If {lean}`x` lies over a point
{lean}`y` lying on the single facet {lean}`j`, whose normal {lean}`u j` is primitive, the isotropy
group of {lean}`x` in the labelled kernel torus has {lean}`m j` elements. -/
theorem natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton
    (hi : IsIntegralLattice i) (hm : ∀ j, m j ≠ 0)
    (hy : ∀ j, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
      (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 + m j * c j = y (i (m j • u j)))
    {j : ι} (hA : activeSet (facetPairing i u) c y = {j}) (hj : IsPrimitive (u j)) :
    Nat.card ((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
        AddAction.stabilizer (ι → AddCircle (2 * π)) x : AddSubgroup (ι → AddCircle (2 * π))) =
      m j := by
  -- The saturation of a primitive vector is the line it spans.
  have hsat : facetSaturation i u (activeSet (facetPairing i u) c y) =
      AddSubgroup.zmultiples (u j) := by
    rw [hA, hi.facetSaturation_singleton hj]
  -- The labelled lattice is the line spanned by the labelled normal.
  have hlab : (labeledActiveLattice i u c m y).toAddSubgroup =
      AddSubgroup.zmultiples (m j • u j) := by
    rw [labeledActiveLattice_def, hA, image_singleton,
      Submodule.span_singleton_toAddSubgroup_eq_zmultiples]
  rw [natCard_ker_facetTorusHom_nsmul_inf_stabilizer_eq_relIndex hi.injective hm hy
      (hA ▸ linearIndepOn_singleton_of_isPrimitive hi.injective hj),
    hsat, hlab, hj.relIndex_zmultiples_nsmul]

/-- *Over a facet the isotropy group is cyclic.* If {lean}`x` lies over a point {lean}`y` lying on
the single facet {lean}`j`, whose normal {lean}`u j` is primitive, the isotropy group of {lean}`x`
in the labelled kernel torus is cyclic, of order {lean}`m j` by
{name}`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton`. -/
theorem isAddCyclic_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton
    (hi : IsIntegralLattice i) (hm : ∀ j, m j ≠ 0)
    (hy : ∀ j, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
      (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 + m j * c j = y (i (m j • u j)))
    {j : ι} (hA : activeSet (facetPairing i u) c y = {j}) (hj : IsPrimitive (u j)) :
    IsAddCyclic ((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
        AddAction.stabilizer (ι → AddCircle (2 * π)) x : AddSubgroup (ι → AddCircle (2 * π))) := by
  rw [stabilizer_eq_pi_of_forall_eq hy, activeSet_nsmul hm, hA]
  have hs : LinearIndepOn ℝ (fun j ↦ i (m j • u j)) {j} := by
    simpa only [map_nsmul] using
      (linearIndepOn_singleton_of_isPrimitive hi.injective hj).nsmul fun j _ ↦ hm j
  -- The isotropy group is a quotient of the saturation of `u j`, which is cyclic.
  have : IsAddCyclic (facetSaturation i (fun j ↦ m j • u j) {j}) := by
    rw [facetSaturation_nsmul fun j _ ↦ hm j, hi.facetSaturation_singleton hj]
    infer_instance
  let e := facetSaturationQuotientAddEquiv hs two_pi_pos.ne' hi.injective
  exact isAddCyclic_of_surjective (e.toAddMonoidHom.comp (QuotientAddGroup.mk' _))
    (e.surjective.comp (QuotientAddGroup.mk'_surjective _))

/-! ### Labelled rational simple polytopes -/

namespace IsRationalSimple

variable (hΔ : IsRationalSimple i u c)
include hΔ

/-- *Isotropy over a vertex of a labelled polytope.* Let {lean}`x` be a point of the level of the
labelled normals $`m j \cdot u j` of a rational simple polytope in an integral lattice, with moment
value a vertex {lean}`y`. The isotropy group of {lean}`x` in the labelled kernel torus has as many
elements as the quotient of the lattice by the labelled lattice
{name}`TauCeti.Toric.labeledActiveLattice` of {lean}`y`, the structure group of {lean}`y` in
Lerman–Tolman's correspondence. This quotient is finite
({name}`TauCeti.Toric.IsRationalSimple.finite_quotient_labeledActiveLattice`), and its order is the
product of the active labels times the index of the vertex cone lattice
({name}`TauCeti.Toric.card_quotient_labeledActiveLattice`). -/
theorem natCard_ker_facetTorusHom_nsmul_inf_stabilizer (hi : IsIntegralLattice i)
    (hm : ∀ j, m j ≠ 0)
    (hy : ∀ j, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ^ 2 +
      (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ^ 2) / 2 + m j * c j = y (i (m j • u j)))
    (hyv : y ∈ (facetPolyhedron i u c).extremePoints ℝ) :
    Nat.card ((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
        AddAction.stabilizer (ι → AddCircle (2 * π)) x : AddSubgroup (ι → AddCircle (2 * π))) =
      Nat.card (N ⧸ labeledActiveLattice i u c m y) := by
  have := hi.finiteDimensional
  exact natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_span_eq_top hi.injective hm hy
    (hΔ.linearIndepOn_real_activeSet hi hyv.1)
    (mem_extremePoints_facetPolyhedron_iff_span_eq_top.1 hyv).2

/-- *Finite isotropy.* For a rational simple polytope in an integral lattice with positive
labels, every point of the level of the labelled normals has a finite isotropy group in the
labelled kernel torus. -/
theorem finite_ker_facetTorusHom_nsmul_inf_stabilizer (hi : IsIntegralLattice i)
    (hm : ∀ j, m j ≠ 0) (x : delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j)) :
    Finite ((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
        AddAction.stabilizer (ι → AddCircle (2 * π)) x : AddSubgroup (ι → AddCircle (2 * π))) := by
  have := hi.finiteDimensional
  obtain ⟨y, hy⟩ := mem_delzantLevel_iff.1 x.property
  have hyΔ : y ∈ facetPolyhedron i u c :=
    facetPolyhedron_nsmul hm (i := i) (u := u) (c := c) ▸ mem_facetPolyhedron_of_forall_eq _ hy
  -- The facets active at `y` are active at a vertex `v`, whose isotropy group is finite and
  -- contains that of `x`.
  obtain ⟨v, hv, hsub⟩ := exists_mem_extremePoints_activeSet_subset
    (isCompact_facetPolyhedron_of_isBounded hΔ.isBounded) hyΔ
  have hle : (facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
        AddAction.stabilizer (ι → AddCircle (2 * π)) x ≤
      (facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
        AddSubgroup.pi (activeSet (facetPairing i u) c v)ᶜ (fun _ ↦ ⊥) := by
    rw [stabilizer_eq_pi_of_forall_eq hy, activeSet_nsmul hm]
    refine inf_le_inf_left _ fun θ hθ ↦ (AddSubgroup.mem_pi _).2 fun j hj ↦ ?_
    exact (AddSubgroup.mem_pi _).1 hθ j fun h ↦ hj (hsub h)
  have hfin : Finite ((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
      AddSubgroup.pi (activeSet (facetPairing i u) c v)ᶜ (fun _ ↦ ⊥) :
        AddSubgroup (ι → AddCircle (2 * π))) := by
    have := hΔ.finite_quotient_labeledActiveLattice hi hv fun j _ ↦ hm j
    refine Nat.finite_of_card_ne_zero ?_
    rw [natCard_ker_facetTorusHom_nsmul_inf_pi_of_span_eq_top hi.injective hm
      (hΔ.linearIndepOn_real_activeSet hi hv.1)
      (mem_extremePoints_facetPolyhedron_iff_span_eq_top.1 hv).2, ← labeledActiveLattice_def]
    exact Nat.card_pos.ne'
  exact Finite.of_injective _ (AddSubgroup.inclusion_injective hle)

/-- *The labels of a rational simple polytope are the facet isotropy orders.* For a rational simple
polytope in an integral lattice with positive labels {lean}`m`, every facet {lean}`j` contains a
point $`y` lying on no other facet, and over $`y` there is a point $`x` of the level of the labelled
normals whose isotropy group in the labelled kernel torus has exactly {lean}`m j` elements. -/
theorem exists_natCard_ker_facetTorusHom_nsmul_inf_stabilizer_eq (hi : IsIntegralLattice i)
    (hm : ∀ j, m j ≠ 0) (j : ι) :
    ∃ x : delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j), ∃ y : StrongDual ℝ V,
      (∀ k, ((x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 k ^ 2 +
        (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 k ^ 2) / 2 + m k * c k =
          y (i (m k • u k))) ∧
      activeSet (facetPairing i u) c y = {j} ∧
      Nat.card ((facetTorusHom i (fun j ↦ m j • u j) (2 * π)).ker ⊓
          AddAction.stabilizer (ι → AddCircle (2 * π)) x :
        AddSubgroup (ι → AddCircle (2 * π))) = m j := by
  have := hi.finiteDimensional
  obtain ⟨y, hyΔ, hA⟩ := hΔ.irredundant j
  -- The labelled presentation describes the same polytope, so some point of its level lies over
  -- `y`.
  obtain ⟨x, hx, hxy⟩ : y ∈ {y : StrongDual ℝ V | ∃ x ∈ delzantLevel i (fun j ↦ m j • u j)
      (fun j ↦ m j * c j), ∀ j, (x.1 j ^ 2 + x.2 j ^ 2) / 2 + m j * c j = y (i (m j • u j))} := by
    rwa [setOf_exists_mem_delzantLevel, facetPolyhedron_nsmul hm]
  exact ⟨⟨x, hx⟩, y, hxy, hA,
    natCard_ker_facetTorusHom_nsmul_inf_stabilizer_of_activeSet_eq_singleton (x := ⟨x, hx⟩) hi hm
      hxy hA (hΔ.isPrimitive j)⟩

end IsRationalSimple

end TauCeti.Toric
