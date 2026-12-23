/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Ring
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Proper
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.RingTheory.TestRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The functor of points of a proper scheme is proper

For a scheme $`X`, the functor of points on rings sends a ring $`A` to the set of morphisms
$`\operatorname{Spec} A \longrightarrow X`. A morphism
$`s : X \longrightarrow \operatorname{Spec} R` gives each point
$`x : \operatorname{Spec} A \longrightarrow X` a structure map $`R \longrightarrow A`, the ring map
whose spectrum is $`x \gg s`. When $`s` is separated and universally closed, for instance proper,
the functor of points with these structure maps is proper over $`R` in the sense of
{name}`CategoryTheory.Functor.IsProperOver`: two points agree exactly after the ring maps that kill
an ideal, because $`X` is separated, and one point $`a \in X(T)` is universal for the valuative
criterion. For $`a` take the disjoint union of a finite affine open cover of $`X`. A point with
values in an algebraically closed field $`K` whose structure map sends $`R` into a valuation ring
$`O` of $`K` extends to an $`O`-point by the valuative criterion for the universally closed $`s`,
and every $`O`-point factors through $`a`, since any two elements of $`O` are comparable for
divisibility.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.isProperOver_ringPointsToBase`: for a separated and
  universally closed morphism $`s`, the functor of points of $`X`
  ({name}`AlgebraicGeometry.Scheme.ringPoints`, with the structure maps
  {name}`AlgebraicGeometry.Scheme.Hom.ringPointsToBase`) is proper over $`R`. In particular this
  holds for a proper $`s`.

## References

* grh-lean, https://github.com/lsernau/grh-lean (revision [72fead1][grhlean-72fead1]), file
  [src/Lib/General/Geometry/PointsOfProperSchemes.lean][PointsOfProperSchemes] (declaration
  the source's main theorem); Apache 2.0, Copyright 2026 Anthropic, PBC.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PointsOfProperSchemes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Geometry/PointsOfProperSchemes.lean
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (s : X ⟶ Spec R)

/-- *The functor of points of a proper scheme is proper.* For a separated and universally closed
morphism {lean}`s : X ⟶ Spec R`, for instance a proper one, the functor of points of {lean}`X` on
rings, with the structure maps given by {lean}`s`, is proper over {lean}`R`. -/
theorem isProperOver_ringPointsToBase [IsSeparated s] [UniversallyClosed s] :
    X.ringPoints.IsProperOver s.ringPointsToBase where
  isSeparated := by
    have : X.IsSeparated := .of_isSeparated s
    exact Functor.isSeparated_iff.2 fun A x y ↦
      exists_ideal_le_ker_iff_points_eq (X := X) x y |>.imp fun I hI B f ↦ by
        rw [ringPoints_map_apply, ringPoints_map_apply]
        exact hI B f
  exists_universal_valuative_lift := by
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    obtain ⟨T, a, -, ha⟩ := Scheme.exists_locallyOfFiniteType_forall_factors X
    refine ⟨T, a, fun K _ _ O z hz ↦ ?_⟩
    -- The structure map `R ⟶ K` of `z` lands in `O`, which gives a valuative square for `s`.
    let ρ₀ : R ⟶ CommRingCat.of O :=
      CommRingCat.ofHom ((s.ringPointsToBase.app _ z).down.hom.codRestrict O hz)
    have h_comm : z ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ Spec.map ρ₀ := by
      rw [← specMap_ringPointsToBase_app_down s z, ← Spec.map_comp]
      -- `ρ₀` followed by the inclusion `O ⊆ K` is the structure map of `z`.
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ by simp [ρ₀]))
    have h_val : ValuativeCriterion.Existence s :=
      (UniversallyClosed.eq_valuativeCriterion.le X (Spec R) s inferInstance).left
    obtain ⟨⟨lifting⟩⟩ :=
      h_val { R := O, K := K, i₁ := z, i₂ := Spec.map ρ₀, commSq := ⟨h_comm⟩ }
    -- The `O`-point `lifting.l` factors through `a`, as the valuation ring `O` is a test ring.
    obtain ⟨u, hu⟩ :=
      ha (CommRingCat.of O) TauCeti.IsTestRing.exists_isIdempotentElem_dvd_mul lifting.l
    refine ⟨u, (ringPoints_map_apply X _ a).trans ?_⟩
    rw [Spec.map_comp, Category.assoc, hu]
    exact lifting.fac_left

end AlgebraicGeometry.Scheme.Hom
