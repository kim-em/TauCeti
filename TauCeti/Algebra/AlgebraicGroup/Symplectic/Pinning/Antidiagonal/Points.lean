/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Pinning.Antidiagonal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of the torus and Borel subgroup of the antidiagonal symplectic pinning

The pinning {name}`TauCeti.Symplectic.antidiagPinning` of the subgroup scheme preserving the
antidiagonal alternating form $`Q` =
{forward_lean (ns := TauCeti.Symplectic)}`TauCeti.JAntidiag m R` is the standard pinning of
$`\mathrm{Sp}_{2m}` transported along conjugation by the signed permutation $`P` =
{forward_lean (ns := TauCeti.Symplectic)}`TauCeti.antidiagCongr m R`, with $`P Q P^{\mathsf{T}}` =
{forward_lean (ns := TauCeti.Symplectic)}`JFin m R`. On algebra-valued points, the transport sends a
matrix $`M` preserving {forward_lean (ns := TauCeti.Symplectic)}`JFin` to $`P^{-1} M P`
({name}`TauCeti.Symplectic.constantFormPinning_torus_points`,
{name}`TauCeti.Symplectic.mem_quotientPointsSubgroup_constantFormPinning_borel_iff`). This file
computes the points of the transported torus and Borel subgroup as matrices:

* the torus point of $`t = (t_1, \ldots, t_m)` is
  $`\operatorname{diag}(t_1, \ldots, t_m, t_m^{-1}, \ldots, t_1^{-1})`, the diagonal torus
  $`\operatorname{diag}(t_1, \ldots, t_m, t_1^{-1}, \ldots, t_m^{-1})` of the
  {forward_lean (ns := TauCeti.Symplectic)}`JFin` model with its entries in flag order
  ({forward}`TauCeti.Symplectic.antidiagPinning_torus_points`);
* a point of the group preserving $`Q` lies in the Borel subgroup exactly when its matrix is upper
  triangular ({forward}`TauCeti.Symplectic.mem_quotientPointsSubgroup_antidiagPinning_borel_iff`).

So over every connected nontrivial ring this is the pinning with the diagonal torus and the upper
triangular Borel subgroup, the convention for the symplectic group of the antidiagonal form used
by Cai, Friedberg and Kaplan.

## References

* B. Conrad, _Reductive Group Schemes_ (2014), §5.1, for transporting pinnings.
* Y. Cai, S. Friedberg, E. Kaplan, *Doubling constructions: local and global theory, with an
  application to global functoriality for non-generic cuspidal representations*, Ann. of Math. §1,
  for $`\mathrm{Sp}_{2m}` defined by the antidiagonal form with its diagonal torus and upper
  triangular Borel subgroup.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.Symplectic

open GLSymplecticFin.IsotropicFlag

universe u v

variable (R : Type u) [CommRing R] [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)] (m : ℕ)

/-- *The torus of the antidiagonal pinning on points.* The point of the transported torus given by
$`t = (t_1, \ldots, t_m)` has matrix
$`\operatorname{diag}(t_1, \ldots, t_m, t_m^{-1}, \ldots, t_1^{-1})`: the symplectic diagonal
coordinates $`(t_1, \ldots, t_m, t_1^{-1}, \ldots, t_m^{-1})` read in the flag order. -/
theorem antidiagPinning_torus_points (A : Type v) [CommRing A] [Algebra R A]
    (t : HopfAlgebra.points (R := R)
      (H := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin m) →₀ ℤ))) (CommAlgCat.of R A)) :
    ((GeneralLinear.pointsMulEquiv (m + m)
        ((CommHopfAlgCat.Hom.mapPointsFunctor
          (ConstantForm.coordinateMap R (m + m) (JAntidiag m R))).app (CommAlgCat.of R A)
          ((CommHopfAlgCat.Hom.mapPointsFunctor (antidiagPinning R m).torus.coordinateMap).app
            (CommAlgCat.of R A) t)) : GL (Fin (m + m)) A) :
        Matrix (Fin (m + m)) (Fin (m + m)) A) =
      diagonal fun k ↦ (GLSymplecticFin.diagonalCoordinates
        (GeneralLinear.diagonalTorusCoordinates (SplitTorus.pointsMulEquiv t)) (flagOrder m k) :
          A) := by
  rw [constantFormPinning_torus_points, map_antidiagCongr]
  exact antidiagCongr_inv_mul_diagonal_mul _

/-- *The Borel subgroup of the antidiagonal pinning on points.* A point of the subgroup scheme
preserving the antidiagonal form lies in the transported Borel subgroup exactly when its matrix
is upper triangular. -/
theorem mem_quotientPointsSubgroup_antidiagPinning_borel_iff (A : Type v) [CommRing A]
    [Algebra R A]
    (f : HopfAlgebra.points (R := R)
      (H := ConstantForm.coordinateHopfAlgebra R (m + m) (JAntidiag m R)) (CommAlgCat.of R A)) :
    f ∈ CommHopfAlgCat.quotientPointsSubgroup
        (ConstantForm.coordinateHopfAlgebra R (m + m) (JAntidiag m R)) (antidiagPinning R m).borel
        (CommAlgCat.of R A) ↔
      ((GeneralLinear.pointsMulEquiv (m + m)
        ((CommHopfAlgCat.Hom.mapPointsFunctor
          (ConstantForm.coordinateMap R (m + m) (JAntidiag m R))).app (CommAlgCat.of R A) f) :
          GL (Fin (m + m)) A) : Matrix (Fin (m + m)) (Fin (m + m)) A).BlockTriangular id := by
  rw [mem_quotientPointsSubgroup_constantFormPinning_borel_iff, map_antidiagCongr,
    forall_flagOrder_lt_antidiagCongr_mul_mul_inv_eq_zero_iff]

end TauCeti.Symplectic
