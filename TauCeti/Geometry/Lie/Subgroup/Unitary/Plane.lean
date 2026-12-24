/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal.Plane
public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Adjoint
import TauCeti.Analysis.CStarAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The orthogonal group of a plane and its coadjoint orbits

Let $`V` be a two-dimensional real inner product space, with orthogonal group
$`O(V) = \operatorname{unitary}(V \to_{L[\mathbb{R}]} V)`, a compact Lie group, and special
orthogonal group $`\operatorname{SO}(V)` = {name}`TauCeti.specialOrthogonalGroup` of $`V`. This file
shows that $`\operatorname{SO}(V)` is a maximal torus of $`O(V)` and computes the coadjoint orbits
of $`O(V)`. They show that Kostant's convexity theorem for projected coadjoint orbits needs the
group to be connected.

* *The maximal torus.* $`\operatorname{SO}(V)` is connected and commutative
  ({name}`TauCeti.isConnected_specialOrthogonalGroup_of_finrank_eq_two`,
  {name}`TauCeti.isMulCommutative_specialOrthogonalGroup_of_finrank_eq_two`), since the rotations
  $`\theta \mapsto R_{\theta}` parametrize it, and as a closed subgroup of the compact group $`O(V)`
  it is a torus. It is a maximal torus: a torus containing it is connected and contains $`1`, so it
  lies in the clopen subgroup $`\operatorname{SO}(V)`
  ({forward}`TauCeti.isMaximalTorus_specialOrthogonalGroup_of_finrank_eq_two`). Its Weyl group
  $`N(\operatorname{SO}(V)) / \operatorname{SO}(V)` is $`O(V) / \operatorname{SO}(V)`, of order two
  ({name}`TauCeti.natCard_normalizerQuotient_specialOrthogonalGroup`), and a reflection acts on the
  Lie algebra $`\mathfrak{o}(V)` by $`-1`
  ({name}`TauCeti.adjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two`).
* *Coadjoint orbits.* Since $`O(V)` acts on the dual $`\mathfrak{o}(V)^*` of its Lie algebra by the
  determinant ({name}`TauCeti.coadjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two`), the
  coadjoint orbit of $`\nu` is $`\{\nu, -\nu\}`
  ({forward}`TauCeti.range_coadjointRepresentation_unitary_of_finrank_eq_two`), and its projection
  to the dual of a subspace $`t` of $`\mathfrak{o}(V)` is $`\{\nu|_t, -\nu|_t\}`
  ({forward}`TauCeti.range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two`). The
  orbit of $`\nu` under $`\operatorname{SO}(V)` is the point $`\nu`
  ({forward}`TauCeti.range_coadjointRepresentation_unitary_specialOrthogonalGroup_of_finrank_eq_two`).

For a compact connected Lie group $`K` with maximal torus $`T` and Weyl group $`W`, Kostant's
theorem says that the projection of the coadjoint orbit of $`\nu \in \mathfrak{t}^*` to
$`\mathfrak{t}^*` is the convex hull of the projected Weyl orbit $`W \cdot \nu`
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Height.Kostant")}`TauCeti.Lie.range_domRestrict_coadjointRepresentation_eq_convexHull`).
For the disconnected group $`K = O(V)`, with $`T = \operatorname{SO}(V)`, an open subgroup whose Lie
algebra is therefore all of $`\mathfrak{o}(V)`, the Weyl group acts by $`\pm1` and
$`W \cdot \nu = \{\nu, -\nu\}`. This is also the coadjoint orbit, which is its own projection, while
the convex hull is the segment $`[-\nu, \nu]`
({forward}`TauCeti.convexHull_range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two`).
So for $`\nu \ne 0` the projected orbit is not convex
({forward}`TauCeti.convex_range_domRestrict_coadjointRepresentation_unitary_iff_of_finrank_eq_two`),
and Kostant's equality fails. Only the equality of convex hulls, which holds for every compact group
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Height.Kostant")}`TauCeti.Lie.convexHull_range_domRestrict_coadjointRepresentation`),
survives. For the connected group $`\operatorname{SO}(V)` both sides are the point $`\nu`.

## Main results

* {forward}`TauCeti.isMaximalTorus_specialOrthogonalGroup_of_finrank_eq_two`:
  $`\operatorname{SO}(V)` is a maximal torus of $`O(V)`.
* {forward}`TauCeti.range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two`: the
  projected coadjoint orbits of $`O(V)` are the pairs $`\{\nu|_t, -\nu|_t\}`.
* {forward}`TauCeti.convexHull_range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two`:
  their convex hulls are the segments $`[-\nu|_t, \nu|_t]`.
* {forward}`TauCeti.convex_range_domRestrict_coadjointRepresentation_unitary_iff_of_finrank_eq_two`:
  they are convex only when $`\nu|_t = 0`.

## References

* B. Kostant, _On convexity, the Weyl group and the Iwasawa decomposition_, Annales scientifiques
  de l'École Normale Supérieure 6 (1973), 413–455.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 27.1 (convexity of torus moment maps, applied to a coadjoint orbit).
-/

public section

noncomputable section

open Module Set

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The maximal torus -/

section Torus

variable [CompleteSpace V] (hV : finrank ℝ V = 2)
include hV

/-- *$`\operatorname{SO}(2)` is a maximal torus of $`O(2)`.* In a plane, the special orthogonal
group is a compact connected commutative subgroup of the orthogonal group, and it contains every
torus containing it: a torus is connected and contains $`1`, so it lies in the clopen subgroup
$`\operatorname{SO}(V)`. -/
theorem isMaximalTorus_specialOrthogonalGroup_of_finrank_eq_two :
    Lie.IsMaximalTorus (specialOrthogonalGroup V) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  have hT : Lie.IsTorus (specialOrthogonalGroup V) :=
    ⟨isClosed_specialOrthogonalGroup.isCompact,
      isConnected_specialOrthogonalGroup_of_finrank_eq_two hV,
      isMulCommutative_specialOrthogonalGroup_of_finrank_eq_two hV⟩
  refine Lie.isMaximalTorus_iff.2 ⟨hT, fun T' hT' _ ↦ ?_⟩
  exact hT'.isConnected.isPreconnected.subset_isClopen isClopen_specialOrthogonalGroup
    ⟨1, T'.one_mem, (specialOrthogonalGroup V).one_mem⟩

end Torus

/-! ### Coadjoint orbits -/

section Orbit

variable [FiniteDimensional ℝ V] (hV : finrank ℝ V = 2)
include hV

/-- *The coadjoint orbits of $`O(2)`.* In a plane, the coadjoint orbit of
$`\nu \in \mathfrak{o}(V)^*` under $`O(V)` is $`\{\nu, -\nu\}`: rotations fix {lean}`ν` and
reflections send it to $`-\nu`. -/
theorem range_coadjointRepresentation_unitary_of_finrank_eq_two
    (ν : Dual ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))) :
    range (fun g : unitary (V →L[ℝ] V) ↦
      Lie.coadjointRepresentation ℝ (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) g ν) =
      {ν, -ν} := by
  ext μ
  simp only [mem_range, mem_insert_iff, mem_singleton_iff,
    coadjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two hV]
  constructor
  · rintro ⟨g, rfl⟩
    rcases Unitary.det_eq_one_or_eq_neg_one g with h | h
    · exact Or.inl (by rw [h, one_smul])
    · exact Or.inr (LinearMap.ext fun ξ ↦ by simp [h])
  · rintro (rfl | rfl)
    · exact ⟨1, by simp [ContinuousLinearMap.det]⟩
    · obtain ⟨r, hr⟩ := Unitary.exists_det_eq_neg_one (V := V) (by omega)
      exact ⟨r, LinearMap.ext fun ξ ↦ by simp [hr]⟩

/-- *The projected coadjoint orbits of $`O(2)`.* In a plane, the projection of the coadjoint orbit
of {lean}`ν` to the dual of a subspace {lean}`t` of $`\mathfrak{o}(V)` is $`\{\nu|_t, -\nu|_t\}`.
For {lean}`t` the Lie algebra of the maximal torus $`\operatorname{SO}(V)`, which is all of
$`\mathfrak{o}(V)`, this is the projection in Kostant's convexity theorem. -/
theorem range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two
    (ν : Dual ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))))
    (t : Submodule ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))) :
    range (fun g : unitary (V →L[ℝ] V) ↦ (Lie.coadjointRepresentation ℝ
      (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) g ν).domRestrict t) =
      {ν.domRestrict t, -ν.domRestrict t} := by
  have hneg : (-ν).domRestrict t = -ν.domRestrict t := LinearMap.ext fun ξ ↦ by simp
  rw [range_comp' (fun μ : Dual ℝ _ ↦ μ.domRestrict t),
    range_coadjointRepresentation_unitary_of_finrank_eq_two hV, image_pair, hneg]

/-- *The convex hulls of the projected coadjoint orbits of $`O(2)`.* In a plane, the convex hull of
the projection of the coadjoint orbit of {lean}`ν` to the dual of a subspace {lean}`t` of
$`\mathfrak{o}(V)` is the segment $`[-\nu|_t, \nu|_t]`. For $`t = \mathfrak{o}(V)`, the Lie algebra
of the maximal torus $`\operatorname{SO}(V)`, this is the convex hull of the Weyl orbit
$`\{\nu, -\nu\}` (cf.
{name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Height.Kostant")}`TauCeti.Lie.convexHull_range_domRestrict_coadjointRepresentation`).
-/
theorem convexHull_range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two
    (ν : Dual ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))))
    (t : Submodule ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))) :
    convexHull ℝ (range fun g : unitary (V →L[ℝ] V) ↦ (Lie.coadjointRepresentation ℝ
      (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) g ν).domRestrict t) =
      segment ℝ (-ν.domRestrict t) (ν.domRestrict t) := by
  rw [range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two hV, convexHull_pair,
    segment_symm]

/-- *Kostant's convexity theorem fails for $`O(2)`.* In a plane, the projection of the coadjoint
orbit of {lean}`ν` under the disconnected group $`O(V)` to the dual of a subspace {lean}`t` of
$`\mathfrak{o}(V)` is convex only when {lean}`ν` vanishes on {lean}`t`: otherwise it is the pair
$`\{\nu|_t, -\nu|_t\}`, which omits the midpoint $`0` of its convex hull. For {lean}`t` the Lie
algebra of the maximal torus $`\operatorname{SO}(V)`, the projected orbit is therefore not the
convex hull of the projected Weyl orbit, as it is for compact connected groups
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Height.Kostant")}`TauCeti.Lie.range_domRestrict_coadjointRepresentation_eq_convexHull`).
-/
theorem convex_range_domRestrict_coadjointRepresentation_unitary_iff_of_finrank_eq_two
    {ν : Dual ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))}
    {t : Submodule ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))} :
    Convex ℝ (range fun g : unitary (V →L[ℝ] V) ↦ (Lie.coadjointRepresentation ℝ
      (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) g ν).domRestrict t) ↔
      ν.domRestrict t = 0 := by
  rw [range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two hV]
  refine ⟨fun hc ↦ ?_, fun h ↦ by simp [h]⟩
  -- The midpoint `0` of `ν|_t` and `-ν|_t` lies in the convex set `{ν|_t, -ν|_t}`.
  have h0 := hc (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [smul_neg, add_neg_cancel, mem_insert_iff, mem_singleton_iff] at h0
  rcases h0 with h | h
  · exact h.symm
  · exact neg_eq_zero.1 h.symm

/-- *The coadjoint orbits of $`\operatorname{SO}(2)` are points.* In a plane, the rotations fix
every $`\nu \in \mathfrak{o}(V)^*`, so the orbit of {lean}`ν` under the connected group
$`\operatorname{SO}(V)` is {lean}`({ν} : Set _)`, which is convex, in accordance with Kostant's
theorem. -/
theorem range_coadjointRepresentation_unitary_specialOrthogonalGroup_of_finrank_eq_two
    (ν : Dual ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))) :
    range (fun g : specialOrthogonalGroup V ↦ Lie.coadjointRepresentation ℝ
      (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) g ν) = {ν} := by
  ext μ
  simp only [mem_range, mem_singleton_iff,
    coadjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two hV]
  refine ⟨?_, fun h ↦ ⟨1, ?_⟩⟩
  · rintro ⟨g, rfl⟩
    rw [mem_specialOrthogonalGroup_iff.1 g.property, one_smul]
  · simp [h, ContinuousLinearMap.det]

end Orbit

end TauCeti
