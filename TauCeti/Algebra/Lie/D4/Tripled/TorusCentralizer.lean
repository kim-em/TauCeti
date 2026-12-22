/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.D4.Tripled.GroupScheme
import scripts.DocRoles

set_option doc.verso true

/-!
# The centralizer of the tripled type-D₄ weight torus

Over an infinite field, a point of the tripled type-$`D_4` carrier centralizes the weight torus
exactly when its matrix in the weight basis of $`8v \oplus 8s \oplus 8c` is diagonal. The
twenty-four weights of the three eight-dimensional summands are distinct, and over an infinite field
distinct weights are distinct characters of the split torus, so the torus separates every pair of
basis vectors, including vectors in different summands. The centralizer is therefore the inverse
image of the diagonal torus of $`\operatorname{GL}_{24}`.

This does not identify the diagonal carrier points with the image of the weight torus, so it is
not the statement that the weight torus is its own centralizer, nor its maximality.

## Main results

* {forward}`TauCeti.D4Tripled.mem_centralizer_range_weightTorusPoints_iff_isDiag`: a carrier point
  centralizes the weight torus exactly when its matrix is diagonal.
* {forward}`TauCeti.D4Tripled.centralizer_range_weightTorusPoints_eq_comap_diagonalTorus`: the
  centralizer is the inverse image of the diagonal torus.

## References

* J. E. Humphreys, _Linear Algebraic Groups_, §§16 and 26.
* {module -checked}`TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.TorusCentralizer`, whose
  character-separation argument for the short-root $`F_4` weight torus is the source of the general
  criterion {name}`TauCeti.mem_centralizer_range_iff_isDiag_of_coe_eq_diagGL` applied here.
-/

public section

namespace TauCeti.D4Tripled

variable {k : Type*} [Field k] [Infinite k]

/-- Over an infinite field, a point of the tripled type-$`D_4` carrier centralizes the weight torus
exactly when its matrix is diagonal. -/
@[simp]
theorem mem_centralizer_range_weightTorusPoints_iff_isDiag (g : points k) :
    g ∈ Subgroup.centralizer (Set.range (weightTorusPoints k)) ↔
      ((g : GL (Fin 24) k) : Matrix (Fin 24) (Fin 24) k).IsDiag :=
  mem_centralizer_range_iff_isDiag_of_coe_eq_diagGL
    (fun s ↦ (coe_weightTorusPoints k s).trans
      (UniversalEnvelopingAlgebra.kostantTorusMatrix_apply _ _ _ s))
    (fun _ _ hij ↦ exists_torusCharacter_ne (DynkinType.d4TripledWeight_injective.ne hij)) g

/-- Over an infinite field, the centralizer of the tripled type-$`D_4` weight torus is the inverse
image of the diagonal torus of $`\operatorname{GL}_{24}`. -/
theorem centralizer_range_weightTorusPoints_eq_comap_diagonalTorus :
    Subgroup.centralizer (Set.range (weightTorusPoints k)) =
      (diagonalTorus k 24).comap (points k).subtype := by
  ext g
  simp only [mem_centralizer_range_weightTorusPoints_iff_isDiag, Subgroup.mem_comap,
    Subgroup.subtype_apply, mem_diagonalTorus_iff]

end TauCeti.D4Tripled
