/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Conjugation
public import TauCeti.Topology.ComplexProjectiveSpace.HermitianProjector
public import TauCeti.Topology.Grassmannian.Plucker

import TauCeti.LinearAlgebra.ExteriorPower.Plucker.CrossProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The Plücker map of the planes of $`\mathbb{C}^3`

A plane $`P` of $`\mathbb{C}^3` spanned by $`u` and $`v` has as Plücker coordinates the
$`2 \times 2` minors of $`(u, v)`, the coordinates of $`u \land v` in the basis
$`(e_1 \land e_2, e_2 \land e_0, e_0 \land e_1)` of $`\bigwedge^2 \mathbb{C}^3`. They are the
coordinates of the cross product $`u \times_3 v`, and a change of basis of $`P` multiplies them by
its determinant. So the class of $`u \times_3 v` in the projective plane
$`\mathbb{P}_{\mathbb{C}}(\mathbb{C}^3)` depends only on $`P`: it is the *Plücker point* of $`P`
({forward}`Euclidean.grassmannian.pluckerPoint`), defined here on the Grassmannian
$`G(\mathbb{C}^3, 2)` of planes in projection form ({name}`Euclidean.grassmannian`). It is the
general Plücker map {name}`TauCeti.finiteGrassmannian.pluckerMap` of the plane, with its coordinates
relabelled in that basis, and it can be computed from any two linearly independent vectors of $`P`
({forward}`Euclidean.grassmannian.pluckerPoint_eq_mk_crossProduct`). Its injectivity and continuity
are those of the general map.

The Plücker map is read through the Hermitian structure. The orthogonal complement of $`P` is a line
spanned by a unit vector $`x`, and $`u \times_3 v` is a multiple of $`\operatorname{conj}(x)`: both
are orthogonal to $`u` and $`v` for the bilinear pairing $`u \cdot w = \sum_i u_i w_i`, since
$`\operatorname{conj}(x) \cdot u = \langle x, u \rangle_{\mathbb{C}}`. So the Plücker point of $`P`
is $`[\operatorname{conj}(x)]`
({forward}`Euclidean.grassmannian.pluckerPoint_eq_of_mem_orthogonal`), and the Plücker point of the
plane $`L^\perp` orthogonal to a line $`L` is the conjugate line $`\operatorname{conj}(L)`
({forward}`Euclidean.grassmannian.pluckerPoint_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`).
Consequently the Plücker map is a homeomorphism of $`G(\mathbb{C}^3, 2)` onto the projective plane
({forward}`Euclidean.grassmannian.pluckerHomeomorph`): the composite of the passage
$`P \mapsto P^\perp` to lines, of the identification of lines with $`\mathbb{CP}^2`, and of complex
conjugation.

This is the form in which the Kirillov–Kostant–Souriau form of the coadjoint orbit of rank-two
projectors of $`U(3)` is compared with the Fubini–Study form, in
{module -checked}`TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace.Plucker`.

## Main definitions

* {forward_lean}`Euclidean.grassmannian.pluckerPoint P`: the Plücker point of a plane $`P` of
  $`\mathbb{C}^3`.
* {forward}`Euclidean.grassmannian.pluckerHomeomorph`: the Plücker map as a homeomorphism
  $`G(\mathbb{C}^3, 2) \simeq_{t} \mathbb{P}_{\mathbb{C}}(\mathbb{C}^3)`.

## Main results

* {forward}`Euclidean.grassmannian.pluckerPoint_eq_mk_crossProduct`: the Plücker point is the class
  of the cross product of any two linearly independent vectors of the plane.
* {forward}`Euclidean.grassmannian.pluckerPoint_eq_of_mem_orthogonal`: it is the conjugate of a unit
  normal of the plane.
* {forward}`Euclidean.grassmannian.pluckerPoint_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`:
  the Plücker point of $`L^\perp` is $`\operatorname{conj}(L)`.

## References

* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 1,
  Section 5 (the Plücker embedding of Grassmannians).
-/

public section

noncomputable section

open Matrix Module Metric TauCeti TauCeti.ComplexProjectiveSpace
open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Euclidean.grassmannian

/-- The point of Tau Ceti's finite Grassmannian of planes of {lean}`Fin 3 → ℂ` with the same plane
as the projector {lean}`P`. -/
private def toFinite (P : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2) :
    finiteGrassmannian ℂ 2 3 :=
  (finiteGrassmannianHomeomorph 2 (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 3)))).symm P

private theorem toLp_mem_range_iff (P : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2)
    (u : Fin 3 → ℂ) :
    WithLp.toLp 2 u ∈ (P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).range ↔
      u ∈ (toFinite P).val := by
  rw [← finiteGrassmannian.mem_toEuclidean, toFinite, toEuclidean_finiteGrassmannianHomeomorph_symm]
  simp

/-- The *Plücker point* of a plane {lean}`P` of $`\mathbb{C}^3`: the class in the projective plane
{lean}`ℙ ℂ (Fin 3 → ℂ)` of the Plücker coordinates of {lean}`P`, the $`2 \times 2` minors of a basis
$`(u, v)` of {lean}`P`, written in the basis $`(e_1 \land e_2, e_2 \land e_0, e_0 \land e_1)` of
$`\bigwedge^2 \mathbb{C}^3`. It is the general Plücker map
{name}`TauCeti.finiteGrassmannian.pluckerMap` of the plane, with the coordinates relabelled by
{name}`TauCeti.pluckerCrossEquiv` so that they are those of the cross product $`u \times_3 v`
({forward}`Euclidean.grassmannian.pluckerPoint_eq_mk_crossProduct`). -/
def pluckerPoint (P : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.map (pluckerCrossEquiv ℂ).toLinearMap (pluckerCrossEquiv ℂ).injective
    (finiteGrassmannian.pluckerMap (toFinite P))

/-- *The Plücker point is computed by any basis*: for linearly independent vectors {lean}`u` and
{lean}`v` of the plane {lean}`P` of $`\mathbb{C}^3`, that is with {lean}`u ⨯₃ v ≠ 0`, the Plücker
point of {lean}`P` is the class of the cross product $`u \times_3 v`, whose coordinates are the
$`2 \times 2` minors of $`(u, v)`. -/
theorem pluckerPoint_eq_mk_crossProduct (P : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2)
    {u v : Fin 3 → ℂ}
    (hu : WithLp.toLp 2 u ∈ (P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).range)
    (hv : WithLp.toLp 2 v ∈ (P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).range)
    (huv : u ⨯₃ v ≠ 0) :
    pluckerPoint P = Projectivization.mk ℂ (u ⨯₃ v) huv := by
  have hli : LinearIndependent ℂ ![u, v] := crossProduct_ne_zero_iff_linearIndependent.1 huv
  have hspan :
      finiteGrassmannian.frameSpan (⟨![u, v], hli⟩ : finiteFullRankFrame ℂ 2 3) = toFinite P := by
    refine Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_ ?_)
    · rw [finiteGrassmannian.coe_frameSpan, Submodule.span_le, Set.range_subset_iff]
      exact Fin.forall_fin_two.2 ⟨(toLp_mem_range_iff P u).1 hu, (toLp_mem_range_iff P v).1 hv⟩
    · rw [(finiteGrassmannian.frameSpan _).property, (toFinite P).property]
  simp only [pluckerPoint, ← hspan, finiteGrassmannian.pluckerMap_frameSpan,
    Projectivization.map_mk, LinearEquiv.coe_toLinearMap, pluckerCrossEquiv_plucker]

/-- *The Plücker point is the conjugate of a unit normal*: if the unit vector {lean}`x` is
orthogonal to the plane {lean}`P` of $`\mathbb{C}^3`, the Plücker point of {lean}`P` is
$`[\operatorname{conj}(x)]`. -/
theorem pluckerPoint_eq_of_mem_orthogonal (P : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)
    (hx : (x : EuclideanSpace ℂ (Fin 3)) ∈
      (P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).rangeᗮ) :
    pluckerPoint P = homeomorphProjectivization 2 (conjugation 2 (mk 2 x)) := by
  obtain ⟨f, hf⟩ := finiteGrassmannian.frameSpan_surjective (toFinite P)
  have hmem (i : Fin 2) :
      WithLp.toLp 2 (f.val i) ∈
        (P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).range :=
    (toLp_mem_range_iff P _).2 <| by
      rw [← hf, finiteGrassmannian.coe_frameSpan]
      exact Submodule.subset_span ⟨i, rfl⟩
  have huv : f.val 0 ⨯₃ f.val 1 ≠ 0 :=
    crossProduct_ne_zero_iff_linearIndependent.2 <| by
      convert f.property
      ext i : 1
      fin_cases i <;> simp
  rw [pluckerPoint_eq_mk_crossProduct P (hmem 0) (hmem 1) huv]
  exact mk_crossProduct_eq_homeomorphProjectivization_conjugation_mk x huv
    (Submodule.inner_left_of_mem_orthogonal (hmem 0) hx)
    (Submodule.inner_left_of_mem_orthogonal (hmem 1) hx)

/-- *The Plücker point of the plane $`L^\perp` is the conjugate line $`\operatorname{conj}(L)`*: for
a point {lean}`L` of $`\mathbb{CP}^2`, the plane $`L^\perp` of $`\mathbb{C}^3` orthogonal to it, the
image of the projector $`\Pi_L` under $`P \mapsto 1 - P`, has Plücker point
$`\operatorname{conj}(L)`, read in homogeneous coordinates. -/
@[simp]
theorem pluckerPoint_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian
    (h : 1 + 2 = finrank ℂ (EuclideanSpace ℂ (Fin 3))) (L : ComplexProjectiveSpace 2) :
    pluckerPoint (grassmannianOrthogonalHomeomorph h (homeomorphGrassmannian 2 L)) =
      homeomorphProjectivization 2 (conjugation 2 L) := by
  induction L using ComplexProjectiveSpace.inductionOn with | h x => ?_
  refine pluckerPoint_eq_of_mem_orthogonal _ x ?_
  rw [range_coe_grassmannianOrthogonalHomeomorph, range_homeomorphGrassmannian_mk]
  exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _)

/-- *Read in $`\mathbb{CP}^2`, the Plücker point of $`L^\perp` is $`\operatorname{conj}(L)`*:
through the homogeneous coordinates
$`\mathbb{CP}^2 \simeq_{t} \mathbb{P}_{\mathbb{C}}(\mathbb{C}^3)`, the Plücker map of the plane
orthogonal to a line {lean}`L` of $`\mathbb{C}^3` is complex conjugation of $`\mathbb{CP}^2`. -/
theorem homeomorphProjectivization_symm_pluckerPoint_grassmannianOrthogonalHomeomorph
    (h : 1 + 2 = finrank ℂ (EuclideanSpace ℂ (Fin 3))) (L : ComplexProjectiveSpace 2) :
    (homeomorphProjectivization 2).symm
        (pluckerPoint (grassmannianOrthogonalHomeomorph h (homeomorphGrassmannian 2 L))) =
      conjugation 2 L := by
  rw [pluckerPoint_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian,
    Homeomorph.symm_apply_apply]

/-- *The Plücker map is a homeomorphism*
$`G(\mathbb{C}^3, 2) \simeq_{t} \mathbb{P}_{\mathbb{C}}(\mathbb{C}^3)` of the Grassmannian of planes
of $`\mathbb{C}^3` onto the projective plane: the composite of the passage $`P \mapsto P^\perp` to
lines, of the identification of lines with $`\mathbb{CP}^2`, of complex conjugation and of
homogeneous coordinates. Its value at a plane is the Plücker point
({forward}`Euclidean.grassmannian.coe_pluckerHomeomorph`). -/
def pluckerHomeomorph : grassmannian ℂ (EuclideanSpace ℂ (Fin 3)) 2 ≃ₜ ℙ ℂ (Fin 3 → ℂ) :=
  ((grassmannianOrthogonalHomeomorph
      (by simp : 2 + 1 = finrank ℂ (EuclideanSpace ℂ (Fin 3)))).trans
    (homeomorphGrassmannian 2).symm).trans
    ((conjugationHomeomorph 2).trans (homeomorphProjectivization 2))

/-- The Plücker homeomorphism sends a plane to its Plücker point. -/
@[simp]
theorem coe_pluckerHomeomorph : ⇑pluckerHomeomorph = pluckerPoint := by
  funext P
  have h : 1 + 2 = finrank ℂ (EuclideanSpace ℂ (Fin 3)) := by simp
  obtain ⟨L, rfl⟩ : ∃ L, grassmannianOrthogonalHomeomorph h (homeomorphGrassmannian 2 L) = P :=
    ((homeomorphGrassmannian 2).trans (grassmannianOrthogonalHomeomorph h)).surjective P
  rw [pluckerPoint_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian]
  simp only [pluckerHomeomorph, Homeomorph.trans_apply]
  rw [← grassmannianOrthogonalHomeomorph_symm h, Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply, coe_conjugationHomeomorph]

/-- The Plücker point determines the plane. -/
theorem pluckerPoint_injective : Function.Injective pluckerPoint :=
  (Projectivization.map_injective _ (pluckerCrossEquiv ℂ).injective).comp
    (finiteGrassmannian.pluckerMap_injective.comp (Homeomorph.injective _))

/-- Every point of the projective plane is the Plücker point of a plane of $`\mathbb{C}^3`. -/
theorem pluckerPoint_surjective : Function.Surjective pluckerPoint :=
  coe_pluckerHomeomorph ▸ pluckerHomeomorph.surjective

/-- The Plücker map is continuous. -/
theorem continuous_pluckerPoint : Continuous pluckerPoint :=
  (Projectivization.continuous_map (pluckerCrossEquiv ℂ).injective
    (pluckerCrossEquiv ℂ).toLinearMap.continuous_of_finiteDimensional).comp
    (finiteGrassmannian.continuous_pluckerMap.comp (Homeomorph.continuous _))

end Euclidean.grassmannian
