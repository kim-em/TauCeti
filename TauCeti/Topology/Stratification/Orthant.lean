/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Stratification.CellLike
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Algebra.Notation.Support
import TauCeti.Geometry.Manifold.Boundary.Collar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The corner stratification of the orthant

The orthant $`\mathbb{R}\ge0^{\iota} = \iota \to \mathbb{R}\ge0`, for a finite type $`\iota`, is the
local model of a corner: near a configuration broken $`k` times, a compactified moduli space of
Floer trajectories or of pseudoholomorphic curves looks like a neighbourhood of $`0` in
$`\mathbb{R}\ge0^k` times a manifold, each coordinate of $`\mathbb{R}\ge0^k` being a gluing
parameter that vanishes on the corresponding broken stratum. Its faces are indexed by the subsets
$`s \subseteq \iota`: the face of $`s` is the set of points whose coordinates vanish off $`s`, a
copy of $`\mathbb{R}\ge0^s`, and a point lies in the relative interior of the face of its set of
positive coordinates. This file shows that this face stratification is cell-like (Pardon, Example
6.1.4).

* *The half-line.* $`\mathbb{R}\ge0` is a topological manifold of dimension $`1` with boundary
  $`\{0\}` ({forward}`TauCeti.isManifoldBoundaryPair_univ_nnreal`), read as the half-space
  {lean}`EuclideanHalfSpace 1` ({name}`TauCeti.euclideanHalfSpaceOneHomeomorphNNReal`).
* *The orthant.* $`\mathbb{R}\ge0^{\iota}` is a topological manifold of dimension $`\#\iota` whose
  boundary is the set of points with a vanishing coordinate
  ({forward}`TauCeti.isManifoldBoundaryPair_univ_pi_nnreal`). For {forward_lean}`ι = Fin (m + 1)`
  this is the product of the half-line with $`\mathbb{R}\ge0^m`, splitting off the first coordinate,
  and products of manifolds with boundary are manifolds with boundary, their corners being smoothed
  into half-spaces ({name}`TauCeti.IsManifoldBoundaryPair.prod`).
* *The stratification.* The stratum of a point $`x` is its support {name}`Function.support` of $`x`,
  the set $`\{i \mid 0 < x_i\}` of its positive coordinates, ordered by inclusion. The closed
  stratum of $`s` is the face $`\{x \mid x_i = 0 \text{ for } i \notin s\}`
  ({name}`Function.preimage_support_Iic`), and the support of $`x` lies strictly in $`s` exactly
  when $`x` lies on the face of $`s` with a vanishing coordinate in $`s`
  ({name}`Function.preimage_support_Iio`).
* *Cell-likeness.* For finite $`\iota` the stratification is cell-like for the dimension
  $`s \mapsto \#s` ({forward}`TauCeti.isCellLike_support_pi_nnreal`): splitting the coordinates into
  those in $`s` and the others identifies the face of $`s` with $`\mathbb{R}\ge0^s \times \{0\}`,
  and its points with a vanishing coordinate in $`s` with the boundary of $`\mathbb{R}\ge0^s` times
  $`\{0\}`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 6.1.2 and
  Example 6.1.4.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

/-! ### The orthant as a manifold with boundary -/

/-- *The half-line is a manifold with boundary.* $`\mathbb{R}\ge0` is a topological manifold of
dimension $`1` with boundary the point $`0`: it is the half-space {lean}`EuclideanHalfSpace 1`,
through its only coordinate ({name}`TauCeti.euclideanHalfSpaceOneHomeomorphNNReal`), which carries
$`0` to the boundary hyperplane. -/
theorem isManifoldBoundaryPair_univ_nnreal :
    IsManifoldBoundaryPair (univ : Set ℝ≥0) {0} 1 := by
  -- `ℝ≥0` is the one-dimensional half-space, through its only coordinate.
  refine isManifoldBoundaryPair_iff.2 ⟨subset_univ _, fun y _ ↦ Or.inr ⟨0, by norm_num,
    (Homeomorph.Set.univ ℝ≥0).toOpenPartialHomeomorph.trans
      euclideanHalfSpaceOneHomeomorphNNReal.symm.toOpenPartialHomeomorph, by simp,
    fun z _ ↦ by simp⟩⟩

/-- *The orthant is a manifold with boundary.* For a finite type {lean}`κ`, the orthant
$`\kappa \to \mathbb{R}\ge0` is a topological manifold of dimension $`\#\kappa` whose boundary is
the set of points with a vanishing coordinate. -/
theorem isManifoldBoundaryPair_univ_pi_nnreal (κ : Type*) [Finite κ] :
    IsManifoldBoundaryPair (univ : Set (κ → ℝ≥0)) {x | ∃ i, x i = 0} (Nat.card κ) := by
  -- First `κ = Fin m`, by induction on `m`.
  have hfin (m : ℕ) :
      IsManifoldBoundaryPair (univ : Set (Fin m → ℝ≥0)) {x | ∃ i, x i = 0} m := by
    induction m with
    | zero =>
      -- `ℝ≥0^0` is a point, and no point has a vanishing coordinate.
      rw [univ_unique, show {x : Fin 0 → ℝ≥0 | ∃ i, x i = 0} = ∅ by simp]
      exact isManifoldBoundaryPair_singleton _
    | succ m ih =>
      -- Split off the first coordinate: `ℝ≥0^(m + 1) ≃ ℝ≥0 × ℝ≥0^m`.
      let φ := (Fin.consEquivL ℝ≥0 fun _ : Fin (m + 1) ↦ ℝ≥0).toHomeomorph.symm
      convert (isManifoldBoundaryPair_univ_nnreal.prod ih).preimage_homeomorph φ using 1
      · simp
      · ext x
        simp [φ, Fin.exists_fin_succ, Fin.tail]
      · push_cast
        ring
  -- Then any finite `κ`, through a bijection `κ ≃ Fin m`.
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  convert (hfin m).preimage_homeomorph (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ≥0) e.symm).symm
    using 1
  · simp
  · ext x
    simp only [mem_ofPred_eq, mem_preimage, Homeomorph.piCongrLeft_symm_apply]
    exact (e.symm.exists_congr fun _ ↦ Iff.rfl).symm
  · rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### The face stratification -/

variable {ι : Type*}

/-- *The face stratification of the orthant is cell-like* (Pardon, Example 6.1.4). For a finite type
{lean}`ι`, the stratification of the orthant $`\iota \to \mathbb{R}\ge0` by its sets of positive
coordinates, ordered by inclusion, is cell-like for the dimension $`s \mapsto \#s`: the face of $`s`
is a topological manifold of dimension $`\#s` whose boundary is the union of the faces of the proper
subsets of $`s`. -/
theorem isCellLike_support_pi_nnreal [Finite ι] :
    IsCellLike (Function.support : (ι → ℝ≥0) → Set ι) fun s ↦ (s.ncard : ℤ) := by
  refine isCellLike_iff.2 ⟨isStratification_iff.2 fun s ↦ ?_, isCellLikeOn_iff.2 fun s ↦ ?_⟩
  · have hface : {x : ι → ℝ≥0 | ∀ i ∉ s, x i = 0} = ⋂ i ∈ sᶜ, {x | x i = 0} := by
      ext
      simp
    rw [Function.preimage_support_Iic, hface]
    exact isClosed_biInter fun i _ ↦ isClosed_eq (continuous_apply i) continuous_const
  · classical
    rw [univ_inter, univ_inter, Function.preimage_support_Iic, Function.preimage_support_Iio]
    -- Splitting the coordinates into those in `s` and the others identifies the face of `s` with
    -- `ℝ≥0^s × {0}`.
    let φ := Homeomorph.piEquivPiSubtypeProd (· ∈ s) fun _ : ι ↦ ℝ≥0
    convert ((isManifoldBoundaryPair_univ_pi_nnreal {i // i ∈ s}).prod
      (isManifoldBoundaryPair_singleton (0 : {i // i ∉ s} → ℝ≥0))).preimage_homeomorph φ using 1
    · ext x
      simp [φ, funext_iff]
    · ext x
      simp [φ, funext_iff, and_comm]
    · simp [Nat.card_coe_set_eq]

end TauCeti
