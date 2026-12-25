/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Stabilizer
public import TauCeti.NumberTheory.IntegralLattice.Binary.Isometry
public import TauCeti.NumberTheory.IntegralLattice.Binary.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Proper automorphisms of binary lattices and norm-one units

Let $`L` be an integral lattice of rank two with nonzero form, and fix a carrier basis. Writing a
proper isometry of $`L` as its matrix in that basis identifies $`\operatorname{SO}(L)` with the
stabilizer in $`\operatorname{SL}(2, \mathbb{Z})` of the binary norm form, that is, with its proper
automorphs ({name}`TauCeti.IntegralLattice.specialOrthogonalGroupEquivStabilizer`). Through the
primitive part of the norm form, these are the norm-one units of the quadratic order
$`\mathcal{O}(L) = \mathbb{Z}[(\Delta + \sqrt{\Delta})/2]` of the primitive discriminant $`\Delta`:
```
SO(L) ≃* {u ∈ 𝒪(L)ˣ : N(u) = 1}.
```
The unit $`x + y\sqrt{\Delta}` acts by
$`\begin{pmatrix} x - b y & -2 c y \\ 2 a y & x + b y \end{pmatrix}`, where $`(a, b, c)` is the
primitive part of the norm form. The isomorphism depends on the basis only through conjugation, and
it holds for degenerate nonzero forms as well.

The three cases of the unit group give the size of $`\operatorname{SO}(L)`:

* for $`\Delta < 0`, every unit has norm one, so
  $`|\operatorname{SO}(L)| = \#\mathcal{O}(L)^\times`, which is $`6`, $`4` or $`2`;
* for $`\Delta > 0` not a square, Pell's equation gives infinitely many norm-one units, so
  $`\operatorname{SO}(L)` and $`O(L)` are infinite;
* for a nonzero square $`\Delta`, the norm-one units are $`\pm1`, so
  $`\operatorname{SO}(L) = \{\pm 1\}`.

The infinite case is the input that the anisotropic indefinite lattices of rank at least three
need, since their automorphisms are built from those of an anisotropic binary sublattice.

## Main results

* {forward}`TauCeti.IntegralLattice.specialOrthogonalGroupEquivNormOneUnits`:
  $`\operatorname{SO}(L)` is the group of norm-one units of the order of $`L`.
* {forward}`TauCeti.IntegralLattice.card_specialOrthogonalGroup_of_binaryDiscriminant_neg`: for
  negative discriminant, $`|\operatorname{SO}(L)| = \#\mathcal{O}(L)^\times`.
* {forward}`TauCeti.IntegralLattice.infinite_isometry_of_binaryDiscriminant_pos_of_not_isSquare`:
  for positive nonsquare discriminant, $`O(L)` is infinite, and already $`\operatorname{SO}(L)` is,
  by
  {forward (full := TauCeti.IntegralLattice.infinite_specialOrthogonalGroup_of_binaryDiscriminant_pos_of_not_isSquare)}`infinite_specialOrthogonalGroup_of_binaryDiscriminant_pos_of_not_isSquare`.
* {forward}`TauCeti.IntegralLattice.card_specialOrthogonalGroup_of_isSquare_binaryDiscriminant`: for
  a nonzero square discriminant, $`|\operatorname{SO}(L)| = 2`.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §2 and §7.
* J. W. S. Cassels, _Rational Quadratic Forms_, Chapter 13.
-/

public section

open Module Matrix
open scoped MatrixGroups

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
variable (b : Basis (Fin 2) ℤ L)

variable (hV : Module.finrank ℚ V = 2)

/-- *Proper isometries of a binary lattice are norm-one units.* For a rank-two lattice with nonzero
form and a carrier basis {lean}`b`, the proper isometries form a group isomorphic to the norm-one
units of the quadratic order of the primitive discriminant. The inverse is described by
{forward}`map_toMatrix_specialOrthogonalGroupEquivNormOneUnits_symm_apply`. -/
noncomputable def specialOrthogonalGroupEquivNormOneUnits (hL : L.form ≠ 0) :
    specialOrthogonalGroup L ≃* QuadraticOrder.normOneUnits (L.binaryDiscriminant hV)
      (L.binaryDiscriminant_emod_four_eq_zero_or_one hV) :=
  (specialOrthogonalGroupEquivStabilizer b).trans <|
    (MulEquiv.subgroupCongr (BinaryQuadraticForm.stabilizer_primPart _).symm).trans <|
      BinaryQuadraticForm.stabilizerEquivNormOneUnits (L.isPrimitive_binaryNormForm_primPart b hL)
        (L.binaryDiscriminant_eq_discrim_primPart b hV).symm

/-- The proper isometry attached to the norm-one unit $`x + y\sqrt{\Delta}` has matrix
$`\begin{pmatrix} x - b y & -2 c y \\ 2 a y & x + b y \end{pmatrix}` in the carrier basis, read over
$`\mathbb{Q}`, where $`(a, b, c)` is the primitive part of the norm form. -/
theorem map_toMatrix_specialOrthogonalGroupEquivNormOneUnits_symm_apply (hL : L.form ≠ 0)
    (u : QuadraticOrder.normOneUnits (L.binaryDiscriminant hV)
      (L.binaryDiscriminant_emod_four_eq_zero_or_one hV)) :
    (LinearMap.toMatrix b b
        (((specialOrthogonalGroupEquivNormOneUnits b hV hL).symm u : Isometry L L).carrierEquiv :
          L →ₗ[ℤ] L)).map (Int.cast : ℤ → ℚ) =
      let f := (L.binaryNormForm b).primPart
      let O := QuadraticOrder.toSubalgebra (L.binaryDiscriminant hV)
        (L.binaryDiscriminant_emod_four_eq_zero_or_one hV)
      let x := ((u : Oˣ) : QuadraticAlgebra ℚ (L.binaryDiscriminant hV : ℚ) 0).re
      let y := ((u : Oˣ) : QuadraticAlgebra ℚ (L.binaryDiscriminant hV : ℚ) 0).im
      !![x - f.b * y, -2 * f.c * y; 2 * f.a * y, x + f.b * y] := by
  rw [← BinaryQuadraticForm.map_stabilizerEquivNormOneUnits_symm_apply
    (L.isPrimitive_binaryNormForm_primPart b hL)
    (L.binaryDiscriminant_eq_discrim_primPart b hV).symm u,
    specialOrthogonalGroupEquivNormOneUnits, MulEquiv.symm_trans_apply, MulEquiv.symm_trans_apply,
    toMatrix_specialOrthogonalGroupEquivStabilizer_symm_apply, MulEquiv.subgroupCongr_symm_apply]

/-- *Negative discriminant.* For a rank-two lattice of negative primitive discriminant, the proper
isometries are as many as the units of its quadratic order. The unit count is
{name}`QuadraticOrder.card_units_of_neg`: $`6` for $`\Delta = -3`, $`4` for $`\Delta = -4`, and $`2`
otherwise. -/
theorem card_specialOrthogonalGroup_of_binaryDiscriminant_neg
    (hneg : L.binaryDiscriminant hV < 0) :
    Nat.card (specialOrthogonalGroup L) = Nat.card (L.binaryOrder hV)ˣ := by
  rw [Nat.card_congr (specialOrthogonalGroupEquivNormOneUnits
    (finBasisOfFinrankEq ℤ L (L.finrank_carrier.trans hV)) hV
    (L.form_ne_zero_of_binaryDiscriminant_ne_zero hV hneg.ne)).toEquiv,
    QuadraticOrder.normOneUnits_eq_top_of_neg _ _ hneg, Subgroup.card_top, binaryOrder_def]

/-- *Positive nonsquare discriminant.* A rank-two lattice whose primitive discriminant is positive
and not a square has infinitely many proper isometries, by Pell's equation. -/
theorem infinite_specialOrthogonalGroup_of_binaryDiscriminant_pos_of_not_isSquare
    (hpos : 0 < L.binaryDiscriminant hV) (hns : ¬ IsSquare (L.binaryDiscriminant hV)) :
    Infinite (specialOrthogonalGroup L) :=
  (specialOrthogonalGroupEquivNormOneUnits (finBasisOfFinrankEq ℤ L (L.finrank_carrier.trans hV))
    hV (L.form_ne_zero_of_binaryDiscriminant_ne_zero hV hpos.ne')).toEquiv.infinite_iff.mpr
    (QuadraticOrder.infinite_normOneUnits_of_pos_of_not_isSquare _ _ hpos hns)

/-- *Positive nonsquare discriminant.* A rank-two lattice whose primitive discriminant is positive
and not a square has infinitely many isometries. -/
theorem infinite_isometry_of_binaryDiscriminant_pos_of_not_isSquare
    (hpos : 0 < L.binaryDiscriminant hV) (hns : ¬ IsSquare (L.binaryDiscriminant hV)) :
    Infinite (Isometry L L) :=
  have := infinite_specialOrthogonalGroup_of_binaryDiscriminant_pos_of_not_isSquare hV hpos hns
  Infinite.of_injective (Subtype.val : specialOrthogonalGroup L → Isometry L L)
    Subtype.val_injective

/-- *Nonzero square discriminant.* A rank-two lattice whose primitive discriminant is a nonzero
square has exactly two proper isometries, the identity and negation. -/
theorem card_specialOrthogonalGroup_of_isSquare_binaryDiscriminant
    (hsq : IsSquare (L.binaryDiscriminant hV)) (h₀ : L.binaryDiscriminant hV ≠ 0) :
    Nat.card (specialOrthogonalGroup L) = 2 := by
  obtain ⟨s, hs⟩ := hsq
  have hs₀ : s ≠ 0 := by rintro rfl; exact h₀ (by simpa using hs)
  have key (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) (hDs : D = s ^ 2) :
      Nat.card (QuadraticOrder.normOneUnits D hD) = 2 := by
    subst hDs
    exact QuadraticOrder.card_normOneUnits_sq s hs₀
  rw [Nat.card_congr (specialOrthogonalGroupEquivNormOneUnits
    (finBasisOfFinrankEq ℤ L (L.finrank_carrier.trans hV)) hV
    (L.form_ne_zero_of_binaryDiscriminant_ne_zero hV h₀)).toEquiv]
  exact key _ _ (hs.trans (sq s).symm)

end TauCeti.IntegralLattice
