/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Centralizer.Basic
public import TauCeti.LinearAlgebra.End.Nilpotent.Centralizer
import TauCeti.Algebra.Lie.AdjointAction.Regular
import TauCeti.Algebra.Lie.GeneralLinear.NilpotentOrbit
import TauCeti.Combinatorics.Enumerative.Partition.ColumnSquares
import scripts.DocRoles

set_option doc.verso true

/-!
# Centralizers and adjoint orbits of nilpotent matrices in the general linear group

Let $`X` be a nilpotent $`n \times n` matrix over a field $`k`, viewed as an element $`x` of the Lie
algebra of $`\operatorname{GL}_n` through {name}`TauCeti.GeneralLinear.cotangentDualMatrixEquiv`.
Write $`\lambda` for the Jordan partition of $`X` and $`\lambda'` for its conjugate. This file
computes the dimensions of the scheme-theoretic centralizer $`C_{\operatorname{GL}}(X)` and of the
adjoint orbit of $`X` from $`\lambda`:

* the tangent space $`[\mathfrak{gl}_n, x]` has dimension $`n^2 - \sum_j (\lambda'_j)^2`, over any
  field;
* in characteristic zero, $`\dim C_{\operatorname{GL}}(X) = \sum_j (\lambda'_j)^2`;
* over an algebraically closed field of characteristic zero, the adjoint orbit of $`X` has
  dimension $`n^2 - \sum_j (\lambda'_j)^2`.

The adjoint orbit has maximal dimension $`n^2 - n` exactly for the regular type $`(n)`. For
$`n \ge 2`, the next largest dimension is $`n^2 - n - 2`, attained exactly for the subregular type
$`(n - 1, 1)`. At sizes zero and one the only nilpotent orbit is the zero orbit. These are the
group-level counterparts of the tangent-space calculations for $`\operatorname{gl}(n)` and
$`\operatorname{sl}(n)` in {module}`TauCeti.Algebra.Lie.GeneralLinear.NilpotentOrbit`.

All statements are written additively, so no truncated subtraction occurs. The Jordan partition is
that of the endomorphism {name}`Matrix.toLinAlgEquiv'` applied to $`X` of {forward_lean}`Fin n → k`.

## Main results

* {forward}`TauCeti.GeneralLinear.finrank_range_ad_add_sum_sq_conjugate_parts`: the dimension of
  $`[\mathfrak{gl}_n, x]`.
* {forward}`TauCeti.GeneralLinear.ringKrullDim_quotient_centralizerHopfIdeal_eq_sum_sq_conjugate_parts`:
  the dimension of $`C_{\operatorname{GL}}(X)`.
* {forward}`TauCeti.GeneralLinear.topologicalKrullDim_range_projectiveOrbitMap_add_sum_sq_conjugate_parts`:
  the dimension of the adjoint orbit of $`X`.
* {forward}`TauCeti.GeneralLinear.topologicalKrullDim_range_projectiveOrbitMap_add_eq_iff`: the
  regular nilpotent orbit.
* {forward}`TauCeti.GeneralLinear.topologicalKrullDim_range_projectiveOrbitMap_add_add_two_eq_iff`:
  the subregular nilpotent orbit.

## References

* D. H. Collingwood and W. M. McGovern, _Nilpotent Orbits in Semisimple Lie Algebras_, Van
  Nostrand Reinhold, 1993, §6.1, for centralizers and orbit dimensions of nilpotent matrices.
-/

public section

open Matrix Module

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} [Field k] {n : ℕ}

/-- *The tangent space of a nilpotent orbit in $`\mathfrak{gl}_n`.* For a nilpotent matrix $`X` with
Jordan partition $`\lambda`, the image $`[\mathfrak{gl}_n, x]` of $`\operatorname{ad}(x)` has
dimension $`n^2 - \sum_j (\lambda'_j)^2`, where $`\lambda'` is the conjugate partition. -/
theorem finrank_range_ad_add_sum_sq_conjugate_parts
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)))
    (hx : IsNilpotent (toLinAlgEquiv' (cotangentDualMatrixEquiv x))) :
    finrank k (LinearMap.range (LieAlgebra.ad k _ x)) +
        ((End.jordanPartition (toLinAlgEquiv' (cotangentDualMatrixEquiv x)) hx).conjugate.parts.map
          (· ^ 2)).sum =
      n * n := by
  let := LieRing.ofAssociativeRing (A := Matrix (Fin n) (Fin n) k)
  let e := (Derivation.cotangentDualLieEquiv (R := k) (H := coordinateHopfAlgebra k n)).trans
    (tangentLieEquivMatrix (R := k) (B := k) n)
  have he : e x = cotangentDualMatrixEquiv x := by
    rw [LieEquiv.trans_apply, tangentLieEquivMatrix_apply, Derivation.cotangentDualLieEquiv_apply,
      ← cotangentDualMatrixEquiv_apply]
  rw [← e.finrank_range_ad_apply x, he]
  simpa only [Fintype.card_fin, sq] using
    (cotangentDualMatrixEquiv x).finrank_range_ad_add_sum_sq_conjugate_parts hx

section CharZero

variable [CharZero k]

/-- *The centralizer of a nilpotent matrix in $`\operatorname{GL}_n`.* Over a field of
characteristic zero, the centralizer of a nilpotent matrix $`X` in $`\operatorname{GL}_n` has
dimension $`\sum_j (\lambda'_j)^2`, where $`\lambda'` is the conjugate of the Jordan partition of
$`X`. -/
theorem ringKrullDim_quotient_centralizerHopfIdeal_eq_sum_sq_conjugate_parts
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)))
    (hx : IsNilpotent (toLinAlgEquiv' (cotangentDualMatrixEquiv x))) :
    ringKrullDim (coordinateHopfAlgebra k n ⧸
        (centralizerHopfIdeal (coordinateHopfAlgebra k n) x).toIdeal) =
      (((End.jordanPartition (toLinAlgEquiv' (cotangentDualMatrixEquiv x)) hx).conjugate.parts.map
        (· ^ 2)).sum : ℕ) := by
  rw [ringKrullDim_quotient_centralizerHopfIdeal_eq_finrank_centralizer,
    finrank_centralizer_eq_sum_sq_conjugate_jordanPartition]

attribute [local instance] Derivation.adjointComodule Comodule.prodTrivial

variable [IsAlgClosed k]

/-- *The dimension of a nilpotent orbit in $`\operatorname{GL}_n`.* Over an algebraically closed
field of characteristic zero, the adjoint orbit of a nilpotent matrix $`X` has dimension
$`n^2 - \sum_j (\lambda'_j)^2`, where $`\lambda'` is the conjugate of the Jordan partition of $`X`.
-/
theorem topologicalKrullDim_range_projectiveOrbitMap_add_sum_sq_conjugate_parts
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)))
    (hx : IsNilpotent (toLinAlgEquiv' (cotangentDualMatrixEquiv x))) :
    topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap
        (H := coordinateHopfAlgebra k n)
        ((x, 1) : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)) × k)
        (Module.isUnimodular_mk_one x))) +
      (((End.jordanPartition (toLinAlgEquiv' (cotangentDualMatrixEquiv x)) hx).conjugate.parts.map
        (· ^ 2)).sum : ℕ) = n * n := by
  rw [topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range_ad]
  exact_mod_cast finrank_range_ad_add_sum_sq_conjugate_parts x hx

/-- Over an algebraically closed field of characteristic zero, the adjoint orbit of a nilpotent
matrix in $`\operatorname{GL}_n` has dimension at most $`n^2 - n`. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_add_le
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)))
    (hx : IsNilpotent (toLinAlgEquiv' (cotangentDualMatrixEquiv x))) :
    topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap
        (H := coordinateHopfAlgebra k n)
        ((x, 1) : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)) × k)
        (Module.isUnimodular_mk_one x))) + n ≤ n * n := by
  have h := finrank_range_ad_add_sum_sq_conjugate_parts x hx
  have hle := (End.jordanPartition _ hx).conjugate.le_sum_pow_parts two_ne_zero
  have hcard := finrank_fin_fun k (n := n)
  rw [topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range_ad]
  norm_cast
  omega

/-- *The regular nilpotent orbit in $`\operatorname{GL}_n`.* Over an algebraically closed field of
characteristic zero, the adjoint orbit of a nilpotent matrix has the maximal dimension $`n^2 - n`
exactly when its Jordan partition is the one-row partition $`(n)`. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_add_eq_iff
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)))
    (hx : IsNilpotent (toLinAlgEquiv' (cotangentDualMatrixEquiv x))) :
    topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap
        (H := coordinateHopfAlgebra k n)
        ((x, 1) : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)) × k)
        (Module.isUnimodular_mk_one x))) + n = n * n ↔
      End.jordanPartition (toLinAlgEquiv' (cotangentDualMatrixEquiv x)) hx =
        Nat.Partition.indiscrete _ := by
  have h := finrank_range_ad_add_sum_sq_conjugate_parts x hx
  have hcard := finrank_fin_fun k (n := n)
  rw [← Nat.Partition.sum_pow_conjugate_parts_eq_self_iff _ (by decide : 2 ≠ 1),
    topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range_ad]
  norm_cast
  omega

/-- Over an algebraically closed field of characteristic zero, the adjoint orbit of a nilpotent
matrix in $`\operatorname{GL}_n` whose Jordan type is not regular has dimension at most
$`n^2 - n - 2`. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_add_add_two_le
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)))
    (hx : IsNilpotent (toLinAlgEquiv' (cotangentDualMatrixEquiv x)))
    (hreg : End.jordanPartition (toLinAlgEquiv' (cotangentDualMatrixEquiv x)) hx ≠
      Nat.Partition.indiscrete _) :
    topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap
        (H := coordinateHopfAlgebra k n)
        ((x, 1) : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)) × k)
        (Module.isUnimodular_mk_one x))) + n + 2 ≤ n * n := by
  have h := finrank_range_ad_add_sum_sq_conjugate_parts x hx
  have hle := Nat.Partition.add_two_pow_le_sum_pow_conjugate_parts_add_two _ two_ne_zero hreg
  have hcard := finrank_fin_fun k (n := n)
  rw [topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range_ad]
  norm_cast
  omega

/-- *The subregular nilpotent orbit in $`\operatorname{GL}_n`.* Over an algebraically closed field
of characteristic zero, the adjoint orbit of a nilpotent matrix has dimension two less than the
regular orbit exactly when its Jordan partition is $`(n - 1, 1)`. Neither condition holds for
$`n < 2`. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_add_add_two_eq_iff
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)))
    (hx : IsNilpotent (toLinAlgEquiv' (cotangentDualMatrixEquiv x))) :
    topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap
        (H := coordinateHopfAlgebra k n)
        ((x, 1) : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)) × k)
        (Module.isUnimodular_mk_one x))) + n + 2 = n * n ↔
      (End.jordanPartition (toLinAlgEquiv' (cotangentDualMatrixEquiv x)) hx).parts =
        {n - 1, 1} := by
  have h := finrank_range_ad_add_sum_sq_conjugate_parts x hx
  have hcard := finrank_fin_fun k (n := n)
  have hsub := Nat.Partition.sum_pow_conjugate_parts_add_two_eq_iff (End.jordanPartition _ hx)
    (by decide : 2 ≠ 1)
  -- Only the size inside the multiset `{n - 1, 1}` is rewritten, not the partition's type.
  rw [show ({finrank k (Fin n → k) - 1, 1} : Multiset ℕ) = {n - 1, 1} by rw [hcard]] at hsub
  rw [← hsub, topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range_ad]
  norm_cast
  omega

end CharZero

end TauCeti.GeneralLinear
