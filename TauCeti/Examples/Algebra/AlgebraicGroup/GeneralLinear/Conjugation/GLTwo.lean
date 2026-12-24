/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Chevalley
public import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# The conjugation quotient of $`\operatorname{GL}_2`

For $`H = \operatorname{GL}_2` over a field $`K`, the quotient map
$`\chi : \operatorname{GL}_2 \longrightarrow \operatorname{Conj}_{\operatorname{GL}_2}` is
$`(\operatorname{tr}, \det)`. On $`K`-points, $`\chi(g)` is the restriction of the point $`g` to the
conjugation invariants ({forward}`TauCeti.GeneralLinear.GLTwoConjCheck.chi`); it sends the invariant
coordinates $`c_0, c_1` (the coefficients of the characteristic polynomial of the generic matrix) to
$`\det g` and $`-\operatorname{tr} g`
({forward (full := TauCeti.GeneralLinear.GLTwoConjCheck.chi_charpolyCoeffInvariant_zero)}`chi_charpolyCoeffInvariant_zero`,
{forward (full := TauCeti.GeneralLinear.GLTwoConjCheck.chi_charpolyCoeffInvariant_one)}`chi_charpolyCoeffInvariant_one`),
and two matrices have the same image exactly when they have the same trace and determinant
({forward (full := TauCeti.GeneralLinear.GLTwoConjCheck.chi_eq_chi_iff)}`chi_eq_chi_iff`).

A unipotent matrix $`\begin{pmatrix} 1 & a \\ 0 & 1 \end{pmatrix}` (Mathlib's
{name}`Matrix.GeneralLinearGroup.upperRightHom` applied to $`a`) and the identity both map to
$`(\operatorname{tr}, \det) = (2, 1)`
({forward (full := TauCeti.GeneralLinear.GLTwoConjCheck.chi_upperRightHom)}`chi_upperRightHom`),
although for $`a \ne 0` they are not conjugate
({forward (full := TauCeti.GeneralLinear.GLTwoConjCheck.exists_conj_upperRightHom_eq_one_iff)}`exists_conj_upperRightHom_eq_one_iff`):
$`\chi` does not separate a non-semisimple class from its semisimple part.
-/

public section

open Matrix

namespace TauCeti.GeneralLinear.GLTwoConjCheck

universe u

variable {K : Type u} [Field K]

/-- The image $`\chi(g)` of $`g \in \operatorname{GL}_2(K)` in
$`\operatorname{Conj}_{\operatorname{GL}_2}(K)`: the restriction of the {lean}`K`-point {lean}`g` of
$`\operatorname{GL}_2` to the conjugation invariants. -/
noncomputable def chi (g : GL (Fin 2) K) :
    HopfAlgebra.conjugationInvariants K (coordinateHopfAlgebra K 2) →ₐ[K] K :=
  (generalLinearToPoint (R := K) 2 g).ofConv.comp
    (HopfAlgebra.conjugationInvariants K (coordinateHopfAlgebra K 2)).val

/-- $`\chi(g)` sends the invariant $`c_0` to the constant coefficient $`\det g` of the
characteristic polynomial of {lean}`g`. -/
theorem chi_charpolyCoeffInvariant_zero (g : GL (Fin 2) K) :
    chi g (charpolyCoeffInvariant K 2 0) = det (g : Matrix (Fin 2) (Fin 2) K) := by
  simp [chi, charpoly_fin_two]

/-- $`\chi(g)` sends the invariant $`c_1` to $`-\operatorname{tr} g`. -/
theorem chi_charpolyCoeffInvariant_one (g : GL (Fin 2) K) :
    chi g (charpolyCoeffInvariant K 2 1) = -trace (g : Matrix (Fin 2) (Fin 2) K) := by
  simp [chi, charpoly_fin_two]

/-- *$`\chi = (tr, \det)` on $`\operatorname{GL}_2`*: two matrices have the same image in
$`\operatorname{Conj}_{\operatorname{GL}_2}(K)` exactly when they have the same trace and
determinant. -/
theorem chi_eq_chi_iff (g h : GL (Fin 2) K) :
    chi g = chi h ↔ trace (g : Matrix (Fin 2) (Fin 2) K) = trace (h : Matrix (Fin 2) (Fin 2) K) ∧
      det (g : Matrix (Fin 2) (Fin 2) K) = det (h : Matrix (Fin 2) (Fin 2) K) := by
  rw [chi, chi, comp_val_eq_iff_charpoly_eq, map_genericMatrix_generalLinearToPoint,
    map_genericMatrix_generalLinearToPoint, charpoly_eq_charpoly_iff_fin_two]

/-- *A unipotent matrix and the identity have the same image $`(2, 1)`* in
$`\operatorname{Conj}_{\operatorname{GL}_2}(K)`. -/
theorem chi_upperRightHom (a : K) : chi (GeneralLinearGroup.upperRightHom a) = chi 1 := by
  rw [chi_eq_chi_iff]
  simp [trace_fin_two, det_fin_two, one_fin_two]

/-- *The unipotent matrix $`\begin{pmatrix} 1 & a \\ 0 & 1 \end{pmatrix}` is conjugate to the
identity only when $`a = 0`*: so $`\chi`, which identifies the two, does not separate conjugacy
classes of non-semisimple elements. -/
theorem exists_conj_upperRightHom_eq_one_iff (a : K) :
    (∃ P : GL (Fin 2) K, P * GeneralLinearGroup.upperRightHom a * P⁻¹ = 1) ↔ a = 0 := by
  simp only [conj_eq_one_iff, exists_const]
  exact GeneralLinearGroup.injective_upperRightHom.eq_iff' (AddChar.map_zero_eq_one _)

end TauCeti.GeneralLinear.GLTwoConjCheck
