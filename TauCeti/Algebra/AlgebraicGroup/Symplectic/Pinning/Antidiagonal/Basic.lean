/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Pinning.Congruence
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Smooth
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.IsotropicFlag.Antidiagonal.Congr
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic group of the antidiagonal form

Flag varieties, Schubert cells and many representation-theoretic sources write
$`\operatorname{Sp}_{2m}` as the group preserving the antidiagonal alternating form $`Q` =
{name}`TauCeti.JAntidiag` applied to $`m` and $`R`. The carrier of $`\operatorname{Sp}_{2m}` in Tau
Ceti is instead the constant-form subgroup scheme of {name}`TauCeti.JFin` applied to $`m` and $`R`.
The explicit signed permutation $`P` = {name}`TauCeti.antidiagCongr` applied to $`m` and $`R`
satisfies $`P Q P^{\mathsf{T}}` = {name (full := TauCeti.JFin)}`JFin` applied to $`m` and $`R`
({name}`TauCeti.antidiagCongr_mul_JAntidiag_mul_transpose`), so conjugation by $`P` identifies the
subgroup scheme preserving $`Q` with $`\operatorname{Sp}_{2m}`
({name}`TauCeti.ConstantForm.groupSchemeCongr`). This file records the consequences:

* the subgroup scheme preserving $`Q` is smooth
  ({forward}`TauCeti.Symplectic.instSmoothCoordinateHopfAlgebraJAntidiag`);
* it carries the standard pinning of $`\operatorname{Sp}_{2m}` transported along $`P`
  ({forward}`TauCeti.Symplectic.antidiagPinning`), whose torus and Borel subgroup are the pullbacks
  of the diagonal torus and of the isotropic-flag Borel subgroup of $`\operatorname{Sp}_{2m}`
  ({name}`TauCeti.Symplectic.constantFormPinning_torus`,
  {name}`TauCeti.Symplectic.constantFormPinning_borel`, which apply to it directly since it is an
  abbreviation).

On points, the identification sends a matrix $`M` preserving
{forward_lean (ns := TauCeti.Symplectic)}`JFin` to $`P^{-1} M P`
({name}`TauCeti.ConstantForm.pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraCongr`). By
{name}`TauCeti.antidiagCongr_inv_mul_diagonal_mul` and
{name}`TauCeti.blockTriangular_antidiagCongr_inv_mul_mul_iff`, this conjugation turns the diagonal
torus $`\operatorname{diag}(t_1, \ldots, t_m, t_1^{-1}, \ldots, t_m^{-1})` into
$`\operatorname{diag}(t_1, \ldots, t_m, t_m^{-1}, \ldots, t_1^{-1})` and the isotropic-flag
condition into upper triangularity.

## References

* J. S. Milne, _Algebraic Groups_ (2017), 2.10.
* B. Conrad, _Reductive Group Schemes_ (2014), §5.1, for transporting pinnings.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.Symplectic

universe u

variable (R : Type u) [CommRing R] (m : ℕ)

/-- The subgroup scheme preserving the antidiagonal form is smooth, being isomorphic to
$`\operatorname{Sp}_{2m}` by the signed permutation congruence {name}`TauCeti.antidiagCongr`. -/
instance instSmoothCoordinateHopfAlgebraJAntidiag :
    Algebra.Smooth R (ConstantForm.coordinateHopfAlgebra R (m + m) (JAntidiag m R)) :=
  ConstantForm.smooth_of_congr (antidiagCongr m R) antidiagCongr_mul_JAntidiag_mul_transpose

/-- *The pinning of the antidiagonal model.* The standard pinning of $`\operatorname{Sp}_{2m}`
transported to the subgroup scheme preserving the antidiagonal form along the signed permutation
congruence {name}`TauCeti.antidiagCongr`. Its torus and Borel subgroup are computed by
{name}`TauCeti.Symplectic.constantFormPinning_torus` and
{name}`TauCeti.Symplectic.constantFormPinning_borel`. -/
noncomputable abbrev antidiagPinning [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)] :
    Pinning R (ConstantForm.coordinateHopfAlgebra R (m + m) (JAntidiag m R)) m :=
  constantFormPinning (antidiagCongr m R) antidiagCongr_mul_JAntidiag_mul_transpose

end TauCeti.Symplectic
