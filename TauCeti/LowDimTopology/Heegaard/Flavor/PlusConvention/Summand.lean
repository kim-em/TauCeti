/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.EpsilonTower
public import TauCeti.LowDimTopology.Heegaard.Flavor.PlusConvention
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\varepsilon`-class summands of $`HF^+` in the convention of Ozsváth and Szabó

Let $`H` be a Heegaard diagram, given by its region incidence data
{name}`TauCeti.HeegaardRegionSystem`, whose combinatorial minus differential squares to zero. The
correction term $`d(Y, s)` of Ozsváth and Szabó is the least degree of a nonzero class in the image
of $`HF^\infty(Y, s)` in $`HF^+(Y, s)`, in their convention for $`HF^+`, where
$`CF^+ = CF^\infty / U \cdot CF^-` and a generator $`x` itself has degree $`\operatorname{gr}(x)`.
It is defined spin^c structure by spin^c structure. The comparison of
{module}`TauCeti.LowDimTopology.Heegaard.Flavor.PlusConvention` identifies all of our $`HF^+` with
theirs, and this file restricts it to the summand of each $`\varepsilon`-class $`c` of generators,
which on an actual diagram is the spin^c structure $`s` represented by $`c`.

* *The projections.* The projection of $`CF^\infty` onto the generators of $`c` preserves
  $`U \cdot CF^-`, so it induces a projection of $`CF^\infty / U \cdot CF^-`
  ({forward}`TauCeti.HeegaardRegionSystem.shiftedPlusEpsilonProjection`), which commutes with the
  differential and induces a projection of their $`HF^+`
  ({forward}`TauCeti.HeegaardRegionSystem.shiftedPlusHomologyProjection`). Its image is the summand
  $`HF^+(c)` in their convention
  ({forward}`TauCeti.HeegaardRegionSystem.shiftedPlusHomologySummand`), and their $`HF^+` is the
  internal direct sum of these summands
  ({forward}`TauCeti.HeegaardRegionSystem.isInternal_shiftedPlusHomologySummand`).
* *The identification by class.* Multiplication by $`U` commutes with the projections, so the
  identification of our $`HF^+` with theirs commutes with them
  ({forward}`TauCeti.HeegaardRegionSystem.plusHomologyEquivShiftedPlusHomology_plusHomologyProjection`)
  and carries our summand of each class onto theirs
  ({forward}`TauCeti.HeegaardRegionSystem.map_plusHomologySummand_plusHomologyEquivShiftedPlusHomology`).
* *The tower of a class.* Hence $`q` is the degree of a nonzero class of their $`HF^+(c)` in the
  image of $`HF^\infty` exactly when $`q + 2` is the degree of such a class of ours
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.mem_shiftedEpsilonTowerDegrees_iff_add_two_mem_epsilonTowerDegrees)}`IsMaslovGrading.mem_shiftedEpsilonTowerDegrees_iff_add_two_mem_epsilonTowerDegrees`,
  in the namespace {name}`TauCeti.HeegaardRegionSystem`). So the least degree of the tower of $`c`
  in their convention is
  {name (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom)}`epsilonTowerBottom`
  $`- 2`
  ({forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isLeast_shiftedEpsilonTowerDegrees`); it
  exists exactly when $`HF^-(c)` has positive rank
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.shiftedEpsilonTowerDegrees_nonempty_iff_finrank_ne_zero)}`IsMaslovGrading.shiftedEpsilonTowerDegrees_nonempty_iff_finrank_ne_zero`),
  and when $`HF^-(c)` has rank one, as for a rational homology sphere, the tower degrees are exactly
  this least degree plus $`2 k`, $`k : \mathbb{N}`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.shiftedEpsilonTowerDegrees_eq_range_of_finrank_eq_one)}`IsMaslovGrading.shiftedEpsilonTowerDegrees_eq_range_of_finrank_eq_one`).
  When the minus differential vanishes this least degree is $`gr(x_0)` for a generator $`x_0` of
  least grading in $`c`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isLeast_shiftedEpsilonTowerDegrees_of_minusDifferential_eq_zero)}`IsMaslovGrading.isLeast_shiftedEpsilonTowerDegrees_of_minusDifferential_eq_zero`).

As in {module}`TauCeti.LowDimTopology.Heegaard.Flavor.PlusConvention`, the complexes count domains,
$`\partial^- \circ \partial^- = 0` is a hypothesis, and $`\operatorname{gr}` is an arbitrary Maslov
grading: the least degree of the tower of $`c` is the correction term $`d(Y, s)` only for the
absolute grading, whose normalization is not part of this file.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.shiftedPlusEpsilonProjection`: the projection of
  $`CF^\infty / U \cdot CF^-` onto the summand of a class.
* {forward}`TauCeti.HeegaardRegionSystem.shiftedPlusHomologyProjection`: the projection of the
  $`HF^+` of Ozsváth and Szabó onto the summand of a class.
* {forward}`TauCeti.HeegaardRegionSystem.shiftedPlusHomologySummand`: the summand $`HF^+(c)` of
  their $`HF^+`.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.shiftedEpsilonTowerDegrees`: the degrees of
  the tower in their $`HF^+(c)`.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.isInternal_shiftedPlusHomologySummand`: the $`HF^+` of
  Ozsváth and Szabó is the internal direct sum of its summands over the $`\varepsilon`-classes.
* {forward}`TauCeti.HeegaardRegionSystem.map_plusHomologySummand_plusHomologyEquivShiftedPlusHomology`:
  the identification of the two versions of $`HF^+` carries our $`HF^+(c)` onto theirs.
* {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.mem_shiftedEpsilonTowerDegrees_iff_add_two_mem_epsilonTowerDegrees)}`IsMaslovGrading.mem_shiftedEpsilonTowerDegrees_iff_add_two_mem_epsilonTowerDegrees`,
  in the namespace {name}`TauCeti.HeegaardRegionSystem`: the tower degrees of a class in the two
  conventions differ by two.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isLeast_shiftedEpsilonTowerDegrees`: the
  bottom of the tower of a class in the convention of Ozsváth and Szabó is
  {name (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom)}`epsilonTowerBottom`
  $`- 2`.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.iUnion_shiftedEpsilonTowerDegrees`: the
  towers of the classes make up the tower of their $`HF^+`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the generators $`[x, i]` of
  $`CF^\infty`, the subcomplex $`CF^-` spanned by those with $`i < 0`, and the splitting along
  spin^c structures).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. *173* (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §4, Definition 4.1 (the correction
  term $`d(Y, s)` as the least grading of the image of $`HF^\infty(Y, s)` in $`HF^+(Y, s)`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} [DecidableEq H.EpsilonClass]

section Chains

variable {R : Type*} [CommRing R]

/-- The projection of $`CF^\infty` onto the summand of an $`\varepsilon`-class preserves
$`U \cdot CF^-`. -/
theorem epsilonProjection_mem_shiftedMinusLattice {c : H.EpsilonClass}
    {v : H.Generator →₀ R[T;T⁻¹]} (hv : v ∈ H.shiftedMinusLattice R) :
    H.epsilonProjection R[X] R[T;T⁻¹] c v ∈ H.shiftedMinusLattice R := by
  rw [mem_shiftedMinusLattice_iff_forall_mem_towerPlusSubmodule] at hv ⊢
  intro x
  rw [epsilonProjection_apply, Finsupp.filter_apply]
  split_ifs
  · exact hv x
  · exact zero_mem _

variable (H R) in
/-- The projection of $`CF^\infty / U \cdot CF^-`, the $`CF^+` of Ozsváth and Szabó, onto the
summand of the $`\varepsilon`-class {lean}`c`, induced by that of $`CF^\infty`. -/
noncomputable def shiftedPlusEpsilonProjection (c : H.EpsilonClass) :
    ((H.Generator →₀ R[T;T⁻¹]) ⧸ H.shiftedMinusLattice R) →ₗ[R[X]]
      (H.Generator →₀ R[T;T⁻¹]) ⧸ H.shiftedMinusLattice R :=
  (H.shiftedMinusLattice R).mapQ (H.shiftedMinusLattice R)
    (H.epsilonProjection R[X] R[T;T⁻¹] c)
    fun _ hv => epsilonProjection_mem_shiftedMinusLattice hv

/-- The projection of $`CF^\infty / U \cdot CF^-` sends the class of a chain to the class of its
projection. -/
@[simp]
theorem shiftedPlusEpsilonProjection_mk (c : H.EpsilonClass)
    (v : H.Generator →₀ R[T;T⁻¹]) :
    H.shiftedPlusEpsilonProjection R c (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (H.epsilonProjection R[X] R[T;T⁻¹] c v) :=
  Submodule.mapQ_apply _ _ _ v

/-- The projections of $`CF^\infty / U \cdot CF^-` are idempotent. -/
@[simp]
theorem shiftedPlusEpsilonProjection_shiftedPlusEpsilonProjection (c : H.EpsilonClass)
    (w : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.shiftedMinusLattice R) :
    H.shiftedPlusEpsilonProjection R c (H.shiftedPlusEpsilonProjection R c w) =
      H.shiftedPlusEpsilonProjection R c w := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [shiftedPlusEpsilonProjection_mk, shiftedPlusEpsilonProjection_mk,
    epsilonProjection_epsilonProjection]

/-- The projections of $`CF^\infty / U \cdot CF^-` onto the summands of distinct classes are
orthogonal. -/
@[simp]
theorem shiftedPlusEpsilonProjection_shiftedPlusEpsilonProjection_of_ne {c d : H.EpsilonClass}
    (h : c ≠ d) (w : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.shiftedMinusLattice R) :
    H.shiftedPlusEpsilonProjection R c (H.shiftedPlusEpsilonProjection R d w) = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [shiftedPlusEpsilonProjection_mk, shiftedPlusEpsilonProjection_mk,
    epsilonProjection_epsilonProjection_of_ne h, Submodule.Quotient.mk_zero]

/-- The projections of $`CF^\infty / U \cdot CF^-` add up to the identity map. -/
theorem sum_shiftedPlusEpsilonProjection_eq_id [Fintype H.EpsilonClass] :
    ∑ c, H.shiftedPlusEpsilonProjection R c = LinearMap.id := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  simp_rw [LinearMap.sum_apply, shiftedPlusEpsilonProjection_mk, ← Submodule.mkQ_apply,
    ← map_sum, sum_epsilonProjection (S := R[X]), LinearMap.id_apply]

/-- *The identification of the two versions of $`CF^+` commutes with the projections*, since
multiplication by $`U` commutes with the projection of $`CF^\infty`. -/
theorem plusEquivShiftedPlus_plusEpsilonProjection (c : H.EpsilonClass)
    (w : (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice (ZMod 2)) :
    H.plusEquivShiftedPlus (ZMod 2) (H.plusEpsilonProjection c w) =
      H.shiftedPlusEpsilonProjection (ZMod 2) c (H.plusEquivShiftedPlus (ZMod 2) w) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [plusEpsilonProjection_mk, plusEquivShiftedPlus_mk, plusEquivShiftedPlus_mk,
    shiftedPlusEpsilonProjection_mk, map_smul]

end Chains

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ}

/-- The projection of $`CF^\infty / U \cdot CF^-` onto the summand of an $`\varepsilon`-class
commutes with the plus differential of Ozsváth and Szabó. -/
theorem shiftedPlusEpsilonProjection_comp_shiftedPlusDifferential (c : H.EpsilonClass) :
    H.shiftedPlusEpsilonProjection (ZMod 2) c ∘ₗ H.shiftedPlusDifferential χ =
      H.shiftedPlusDifferential χ ∘ₗ H.shiftedPlusEpsilonProjection (ZMod 2) c := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  simp [infinityDifferential_filter]

section Homology

variable (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)

/-- The projection of the $`HF^+` of Ozsváth and Szabó onto the summand of the $`\varepsilon`-class
{lean}`c`, induced by the projection of $`CF^\infty / U \cdot CF^-`. -/
noncomputable def shiftedPlusHomologyProjection (c : H.EpsilonClass) :
    H.shiftedPlusHomology χ hd →ₗ[(ZMod 2)[X]] H.shiftedPlusHomology χ hd :=
  LinearMap.homologyMap (H.shiftedPlusEpsilonProjection (ZMod 2) c)
    (shiftedPlusDifferential_comp_self_eq_zero hd) (shiftedPlusDifferential_comp_self_eq_zero hd)
    (shiftedPlusEpsilonProjection_comp_shiftedPlusDifferential c)

/-- The projection of the $`HF^+` of Ozsváth and Szabó sends the class of a cycle to the class of
its projection. -/
@[simp]
theorem shiftedPlusHomologyProjection_mk (c : H.EpsilonClass)
    (z : LinearMap.ker (H.shiftedPlusDifferential χ)) :
    H.shiftedPlusHomologyProjection hd c (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.shiftedPlusEpsilonProjection (ZMod 2) c z,
        LinearMap.map_mem_ker_of_comp_eq _
          (shiftedPlusEpsilonProjection_comp_shiftedPlusDifferential c) z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- The projection of the $`HF^+` of Ozsváth and Szabó sends the class of a cycle to the class of
its projection, stated on {name}`LinearMap.homologyπ`. -/
theorem shiftedPlusHomologyProjection_homologyπ (c : H.EpsilonClass)
    (z : LinearMap.ker (H.shiftedPlusDifferential χ)) :
    H.shiftedPlusHomologyProjection hd c ((H.shiftedPlusDifferential χ).homologyπ
        (shiftedPlusDifferential_comp_self_eq_zero hd) z) =
      (H.shiftedPlusDifferential χ).homologyπ (shiftedPlusDifferential_comp_self_eq_zero hd)
        ⟨H.shiftedPlusEpsilonProjection (ZMod 2) c z, LinearMap.map_mem_ker_of_comp_eq _
          (shiftedPlusEpsilonProjection_comp_shiftedPlusDifferential c) z.property⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ z.property

/-- The projections of the $`HF^+` of Ozsváth and Szabó are idempotent. -/
@[simp]
theorem shiftedPlusHomologyProjection_shiftedPlusHomologyProjection (c : H.EpsilonClass)
    (y : H.shiftedPlusHomology χ hd) :
    H.shiftedPlusHomologyProjection hd c (H.shiftedPlusHomologyProjection hd c y) =
      H.shiftedPlusHomologyProjection hd c y :=
  LinearMap.homologyMap_homologyMap_of_comp_eq
    (LinearMap.ext (shiftedPlusEpsilonProjection_shiftedPlusEpsilonProjection c)) y

/-- The projections of the $`HF^+` of Ozsváth and Szabó onto the summands of distinct classes are
orthogonal. -/
@[simp]
theorem shiftedPlusHomologyProjection_shiftedPlusHomologyProjection_of_ne {c d : H.EpsilonClass}
    (h : c ≠ d) (y : H.shiftedPlusHomology χ hd) :
    H.shiftedPlusHomologyProjection hd c (H.shiftedPlusHomologyProjection hd d y) = 0 :=
  LinearMap.homologyMap_homologyMap_of_comp_eq_zero
    (LinearMap.ext (shiftedPlusEpsilonProjection_shiftedPlusEpsilonProjection_of_ne h)) y

/-- The projections of the $`HF^+` of Ozsváth and Szabó add up to the identity. -/
theorem sum_shiftedPlusHomologyProjection [Fintype H.EpsilonClass]
    (y : H.shiftedPlusHomology χ hd) : ∑ c, H.shiftedPlusHomologyProjection hd c y = y :=
  LinearMap.sum_homologyMap_apply_of_sum_eq_id (p := H.shiftedPlusEpsilonProjection (ZMod 2))
    (hp := shiftedPlusEpsilonProjection_comp_shiftedPlusDifferential) _
    sum_shiftedPlusEpsilonProjection_eq_id y

/-- *The projections commute with the map $`HF^\infty \to HF^+` of Ozsváth and Szabó.* -/
theorem infinityToShiftedPlus_infinityHomologyProjection (c : H.EpsilonClass)
    (b : H.infinityHomology χ hd) :
    H.infinityToShiftedPlus hd (H.infinityHomologyProjection hd c b) =
      H.shiftedPlusHomologyProjection hd c (H.infinityToShiftedPlus hd b) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [infinityHomologyProjection_mk, infinityToShiftedPlus_mk, infinityToShiftedPlus_mk,
    shiftedPlusHomologyProjection_mk]
  exact congrArg _ (Subtype.ext (shiftedPlusEpsilonProjection_mk c _).symm)

/-- *The identification of our $`HF^+` with that of Ozsváth and Szabó commutes with the projections
onto the summands of the $`\varepsilon`-classes.* -/
theorem plusHomologyEquivShiftedPlusHomology_plusHomologyProjection (c : H.EpsilonClass)
    (y : H.plusHomology χ hd) :
    H.plusHomologyEquivShiftedPlusHomology hd (H.plusHomologyProjection hd c y) =
      H.shiftedPlusHomologyProjection hd c (H.plusHomologyEquivShiftedPlusHomology hd y) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [plusHomologyProjection_mk, plusHomologyEquivShiftedPlusHomology_mk,
    plusHomologyEquivShiftedPlusHomology_mk, shiftedPlusHomologyProjection_mk]
  exact congrArg _ (Subtype.ext (plusEquivShiftedPlus_plusEpsilonProjection c _))

/-- The *summand $`HF^+(c)` of the $`HF^+` of Ozsváth and Szabó* of the $`\varepsilon`-class
{lean}`c`: the image of the projection onto it, which consists of the classes of the cycles of
$`CF^\infty / U \cdot CF^-` supported on {lean}`c`. For an actual diagram whose domain counts agree
with the holomorphic differential and the spin^c structure $`s` of {lean}`c`, it is $`HF^+(Y, s)` in
their convention. -/
noncomputable def shiftedPlusHomologySummand (c : H.EpsilonClass) :
    Submodule (ZMod 2)[X] (H.shiftedPlusHomology χ hd) :=
  LinearMap.range (H.shiftedPlusHomologyProjection hd c)

/-- The projection of the $`HF^+` of Ozsváth and Szabó onto the summand of {lean}`c` lands in
$`HF^+(c)`. -/
theorem shiftedPlusHomologyProjection_mem_shiftedPlusHomologySummand (c : H.EpsilonClass)
    (y : H.shiftedPlusHomology χ hd) :
    H.shiftedPlusHomologyProjection hd c y ∈ H.shiftedPlusHomologySummand hd c :=
  LinearMap.mem_range_self _ y

variable {hd} in
/-- A class lies in the summand of {lean}`c` of the $`HF^+` of Ozsváth and Szabó exactly when the
projection onto it fixes the class. -/
theorem mem_shiftedPlusHomologySummand_iff {c : H.EpsilonClass} {y : H.shiftedPlusHomology χ hd} :
    y ∈ H.shiftedPlusHomologySummand hd c ↔ H.shiftedPlusHomologyProjection hd c y = y :=
  ⟨by rintro ⟨y, rfl⟩; exact shiftedPlusHomologyProjection_shiftedPlusHomologyProjection hd c y,
    fun h => ⟨y, h⟩⟩

variable {hd} in
/-- A class lies in the summand of {lean}`c` of the $`HF^+` of Ozsváth and Szabó exactly when it is
the class of a cycle of $`CF^\infty / U \cdot CF^-` supported on {lean}`c`. -/
theorem mem_shiftedPlusHomologySummand_iff_exists {c : H.EpsilonClass}
    {y : H.shiftedPlusHomology χ hd} :
    y ∈ H.shiftedPlusHomologySummand hd c ↔
      ∃ z : LinearMap.ker (H.shiftedPlusDifferential χ),
        H.shiftedPlusEpsilonProjection (ZMod 2) c z = z ∧
          (H.shiftedPlusDifferential χ).homologyπ (shiftedPlusDifferential_comp_self_eq_zero hd) z =
            y :=
  LinearMap.mem_range_homologyMap_iff_exists
    (LinearMap.ext (shiftedPlusEpsilonProjection_shiftedPlusEpsilonProjection c))

variable {hd} in
/-- The class of a cycle of $`CF^\infty / U \cdot CF^-` supported on {lean}`c` lies in the summand
of {lean}`c` of the $`HF^+` of Ozsváth and Szabó. -/
theorem homologyπ_mem_shiftedPlusHomologySummand {c : H.EpsilonClass}
    {z : LinearMap.ker (H.shiftedPlusDifferential χ)}
    (hz : H.shiftedPlusEpsilonProjection (ZMod 2) c z = z) :
    (H.shiftedPlusDifferential χ).homologyπ (shiftedPlusDifferential_comp_self_eq_zero hd) z ∈
      H.shiftedPlusHomologySummand hd c :=
  mem_shiftedPlusHomologySummand_iff_exists.mpr ⟨z, hz, rfl⟩

/-- *The splitting of the $`HF^+` of Ozsváth and Szabó along $`\varepsilon`-classes.* It is the
internal direct sum of its summands over the $`\varepsilon`-classes, as the projections onto them
are orthogonal idempotents adding up to the identity. -/
theorem isInternal_shiftedPlusHomologySummand :
    DirectSum.IsInternal (H.shiftedPlusHomologySummand hd) := by
  have := Fintype.ofFinite H.EpsilonClass
  exact LinearMap.isInternal_range_homologyMap Finset.univ
    (fun c => LinearMap.ext (shiftedPlusEpsilonProjection_shiftedPlusEpsilonProjection c))
    (fun _ _ h => LinearMap.ext (shiftedPlusEpsilonProjection_shiftedPlusEpsilonProjection_of_ne h))
    sum_shiftedPlusEpsilonProjection_eq_id

variable {hd} in
/-- A class of our $`HF^+` lies in our summand of {lean}`c` exactly when its image in the $`HF^+` of
Ozsváth and Szabó lies in theirs. -/
theorem plusHomologyEquivShiftedPlusHomology_mem_shiftedPlusHomologySummand_iff
    {c : H.EpsilonClass} {y : H.plusHomology χ hd} :
    H.plusHomologyEquivShiftedPlusHomology hd y ∈ H.shiftedPlusHomologySummand hd c ↔
      y ∈ H.plusHomologySummand hd c := by
  rw [mem_shiftedPlusHomologySummand_iff, mem_plusHomologySummand_iff,
    ← plusHomologyEquivShiftedPlusHomology_plusHomologyProjection,
    (H.plusHomologyEquivShiftedPlusHomology hd).injective.eq_iff]

/-- *The identification of the two versions of $`HF^+` carries our summand $`HF^+(c)` onto that of
Ozsváth and Szabó.* -/
theorem map_plusHomologySummand_plusHomologyEquivShiftedPlusHomology (c : H.EpsilonClass) :
    (H.plusHomologySummand hd c).map (H.plusHomologyEquivShiftedPlusHomology hd).toLinearMap =
      H.shiftedPlusHomologySummand hd c := by
  ext y
  obtain ⟨y, rfl⟩ := (H.plusHomologyEquivShiftedPlusHomology hd).surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    plusHomologyEquivShiftedPlusHomology_mem_shiftedPlusHomologySummand_iff]

end Homology

namespace IsMaslovGrading

variable {gr : H.Generator → ℚ} {hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0}

/-- *The projections of the $`HF^+` of Ozsváth and Szabó preserve degrees*: the projection of
$`CF^\infty` onto the summand of a class preserves degrees. -/
theorem isHomogeneous_shiftedPlusHomologyProjection (h : H.IsMaslovGrading χ gr)
    (c : H.EpsilonClass) :
    LinearMap.IsHomogeneous (H.shiftedPlusHomologyProjection hd c)
      (h.shiftedPlusHomologyGrading hd).piece (h.shiftedPlusHomologyGrading hd).piece 0 := by
  rw [shiftedPlusHomologyProjection, shiftedPlusHomologyGrading_def]
  refine InternalGrading.isHomogeneous_homologyMap _ _ _ _ _ _ _ ?_
  have hG : (H.shiftedPlusGrading (ZMod 2) gr).piece = ((H.infinityGrading (ZMod 2) gr).quotient
      _ (isHomogeneous_shiftedMinusLattice H (ZMod 2) gr)).piece :=
    funext fun _ => by rw [shiftedPlusGrading_piece, InternalGrading.quotient_piece,
      infinityGrading_piece]
  rw [shiftedPlusEpsilonProjection, hG]
  refine InternalGrading.isHomogeneous_mapQ _ _ _ (LinearMap.isHomogeneous_def.2 fun _ _ hv => ?_) _
  simp only [infinityGrading_piece, add_zero] at hv ⊢
  exact epsilonProjection_mem_infinityGradedPiece hv

/-- The summands of the $`HF^+` of Ozsváth and Szabó are homogeneous submodules. -/
theorem isHomogeneous_shiftedPlusHomologySummand (h : H.IsMaslovGrading χ gr)
    (c : H.EpsilonClass) :
    DirectSum.SetLike.IsHomogeneous (h.shiftedPlusHomologyGrading hd).piece
      (H.shiftedPlusHomologySummand hd c) :=
  (h.isHomogeneous_shiftedPlusHomologyProjection c).isHomogeneous_range

section Tower

variable (hd) in
/-- The *degrees of the tower of the $`\varepsilon`-class {lean}`c` in the convention of Ozsváth and
Szabó*: the degrees $`q` of the nonzero homogeneous classes of their summand $`HF^+(c)` which lie in
the image of their $`HF^\infty \to HF^+`. -/
def shiftedEpsilonTowerDegrees (h : H.IsMaslovGrading χ gr) (c : H.EpsilonClass) : Set ℚ :=
  {q | ∃ y ∈ (h.shiftedPlusHomologyGrading hd).piece q,
    y ∈ LinearMap.range (H.infinityToShiftedPlus hd) ∧ y ∈ H.shiftedPlusHomologySummand hd c ∧
      y ≠ 0}

/-- A degree {lean}`q` is a tower degree of {lean}`c` in the convention of Ozsváth and Szabó exactly
when some nonzero class of degree {lean}`q` of their $`HF^+(c)` lies in the image of $`HF^\infty`.
-/
theorem mem_shiftedEpsilonTowerDegrees_iff (h : H.IsMaslovGrading χ gr) {c : H.EpsilonClass}
    {q : ℚ} :
    q ∈ h.shiftedEpsilonTowerDegrees hd c ↔ ∃ y ∈ (h.shiftedPlusHomologyGrading hd).piece q,
      y ∈ LinearMap.range (H.infinityToShiftedPlus hd) ∧ y ∈ H.shiftedPlusHomologySummand hd c ∧
        y ≠ 0 :=
  Iff.rfl

/-- *The tower degrees of a class in the two conventions differ by two*: {lean}`q` is a tower degree
of {lean}`c` in the $`HF^+` of Ozsváth and Szabó exactly when $`q + 2` is one in ours. -/
theorem mem_shiftedEpsilonTowerDegrees_iff_add_two_mem_epsilonTowerDegrees
    (h : H.IsMaslovGrading χ gr) {c : H.EpsilonClass} {q : ℚ} :
    q ∈ h.shiftedEpsilonTowerDegrees hd c ↔ q + 2 ∈ h.epsilonTowerDegrees hd c := by
  rw [mem_shiftedEpsilonTowerDegrees_iff, mem_epsilonTowerDegrees_iff, range_infinityToShiftedPlus]
  refine ⟨fun ⟨y, hy, hyr, hyc, hy0⟩ => ?_, fun ⟨y, hy, hyr, hyc, hy0⟩ => ?_⟩
  · obtain ⟨y, hyr, rfl⟩ := hyr
    exact ⟨y, h.plusHomologyEquivShiftedPlusHomology_mem_piece_iff.mp hy, hyr,
      plusHomologyEquivShiftedPlusHomology_mem_shiftedPlusHomologySummand_iff.mp hyc,
      fun h0 => hy0 (by rw [h0, map_zero])⟩
  · exact ⟨_, h.plusHomologyEquivShiftedPlusHomology_mem_piece_iff.mpr hy,
      Submodule.mem_map_of_mem hyr,
      plusHomologyEquivShiftedPlusHomology_mem_shiftedPlusHomologySummand_iff.mpr hyc,
      by simpa using hy0⟩

/-- The tower degrees of a class in the convention of Ozsváth and Szabó are nonempty exactly when
ours are. -/
theorem shiftedEpsilonTowerDegrees_nonempty_iff (h : H.IsMaslovGrading χ gr)
    (c : H.EpsilonClass) :
    (h.shiftedEpsilonTowerDegrees hd c).Nonempty ↔ (h.epsilonTowerDegrees hd c).Nonempty :=
  ⟨fun ⟨q, hq⟩ =>
      ⟨q + 2, h.mem_shiftedEpsilonTowerDegrees_iff_add_two_mem_epsilonTowerDegrees.mp hq⟩,
    fun ⟨q, hq⟩ => ⟨q - 2, h.mem_shiftedEpsilonTowerDegrees_iff_add_two_mem_epsilonTowerDegrees.mpr
      (by rwa [sub_add_cancel])⟩⟩

/-- *The tower of {lean}`c` in the convention of Ozsváth and Szabó is nonempty exactly when
$`HF^-(c)` has positive rank* over $`(\mathbb{Z}/2)[U]`. -/
theorem shiftedEpsilonTowerDegrees_nonempty_iff_finrank_ne_zero (h : H.IsMaslovGrading χ gr)
    (c : H.EpsilonClass) :
    (h.shiftedEpsilonTowerDegrees hd c).Nonempty ↔
      Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) ≠ 0 := by
  rw [shiftedEpsilonTowerDegrees_nonempty_iff, epsilonTowerDegrees_nonempty_iff_finrank_ne_zero]

/-- *The bottom of the tower of a class in the convention of Ozsváth and Szabó is
{name (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom)}`epsilonTowerBottom`
$`- 2`*: when the image of $`HF^\infty` meets $`HF^+(c)`,
{name (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom)}`epsilonTowerBottom`
$`- 2` is the least degree of a nonzero homogeneous class of their $`HF^+(c)` in the image of
$`HF^\infty`. For the absolute grading of a rational homology sphere and the spin^c structure $`s`
of {lean}`c`, this least degree is their correction term $`d(Y, s)`. -/
theorem isLeast_shiftedEpsilonTowerDegrees (h : H.IsMaslovGrading χ gr) {c : H.EpsilonClass}
    (hne : (h.epsilonTowerDegrees hd c).Nonempty) :
    IsLeast (h.shiftedEpsilonTowerDegrees hd c) (h.epsilonTowerBottom hd c - 2) := by
  have hl := h.isLeast_epsilonTowerBottom hne
  refine ⟨h.mem_shiftedEpsilonTowerDegrees_iff_add_two_mem_epsilonTowerDegrees.mpr
    (by rw [sub_add_cancel]; exact hl.1), fun q hq => ?_⟩
  have := hl.2 (h.mem_shiftedEpsilonTowerDegrees_iff_add_two_mem_epsilonTowerDegrees.mp hq)
  linarith

/-- *The towers of the $`\varepsilon`-classes make up the tower of the $`HF^+` of Ozsváth and
Szabó.*
-/
theorem iUnion_shiftedEpsilonTowerDegrees (h : H.IsMaslovGrading χ gr) :
    ⋃ c, h.shiftedEpsilonTowerDegrees hd c = h.shiftedTowerDegrees hd := by
  ext q
  rw [Set.mem_iUnion, h.mem_shiftedTowerDegrees_iff_add_two_mem_towerDegrees,
    ← h.iUnion_epsilonTowerDegrees, Set.mem_iUnion]
  exact exists_congr fun _ => h.mem_shiftedEpsilonTowerDegrees_iff_add_two_mem_epsilonTowerDegrees

/-- *The tower degrees of a class of rank one in the convention of Ozsváth and Szabó.* If $`HF^-(c)`
has rank one, as for a rational homology sphere, the degrees of the tower of {lean}`c` in their
$`HF^+` are exactly
{name (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom)}`epsilonTowerBottom`
$`- 2 + 2 k` for $`k : \mathbb{N}`. -/
theorem shiftedEpsilonTowerDegrees_eq_range_of_finrank_eq_one (h : H.IsMaslovGrading χ gr)
    {c : H.EpsilonClass} (hc : Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) = 1) :
    h.shiftedEpsilonTowerDegrees hd c =
      Set.range fun k : ℕ => h.epsilonTowerBottom hd c - 2 + 2 * k := by
  ext q
  rw [h.mem_shiftedEpsilonTowerDegrees_iff_add_two_mem_epsilonTowerDegrees,
    h.epsilonTowerDegrees_eq_range_of_finrank_eq_one hc, Set.mem_range, Set.mem_range]
  exact exists_congr fun k => ⟨fun hk => by linarith, fun hk => by linarith⟩

/-- *The bottom of the tower of a class in the convention of Ozsváth and Szabó when the minus
differential vanishes* is $`gr(x_0)`, for a generator {lean}`x₀` of least grading in the class. -/
theorem isLeast_shiftedEpsilonTowerDegrees_of_minusDifferential_eq_zero
    (h : H.IsMaslovGrading χ gr) (h₀ : H.minusDifferential χ = 0) {x₀ : H.Generator}
    (hx₀ : ∀ x, H.epsilonClass x = H.epsilonClass x₀ → gr x₀ ≤ gr x) :
    IsLeast (h.shiftedEpsilonTowerDegrees hd (H.epsilonClass x₀)) (gr x₀) := by
  have hl := h.isLeast_epsilonTowerDegrees_of_minusDifferential_eq_zero (hd := hd) h₀ hx₀
  simpa [h.epsilonTowerBottom_eq_of_isLeast hl] using h.isLeast_shiftedEpsilonTowerDegrees ⟨_, hl.1⟩

end Tower

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
