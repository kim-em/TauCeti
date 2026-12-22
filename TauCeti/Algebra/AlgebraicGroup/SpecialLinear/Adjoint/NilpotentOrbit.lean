/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Orbit
public import TauCeti.Algebra.Lie.GeneralLinear.NilpotentOrbit
import TauCeti.Algebra.Lie.AdjointAction.Regular

set_option doc.verso true

/-!
# Dimensions of nilpotent centralizers and orbits in $`\operatorname{SL}_n`

For a nilpotent element of the actual cotangent-dual Lie algebra of $`\operatorname{SL}_n`, let
$`\lambda` be the Jordan partition of its trace-zero matrix. In characteristic zero and positive
matrix size, its scheme-theoretic group centralizer has dimension $`\sum_j (\lambda'_j)^2 - 1`. Over
an algebraically closed field the adjoint orbit scheme has dimension $`n^2 - \sum_j (\lambda'_j)^2`.
The regular type gives orbit dimension $`n^2 - n`. For $`n \ge 2`, the subregular type gives the
next largest dimension $`n^2 - n - 2`.

These statements concern the existing centralizer Hopf ideal and projective orbit scheme of the
actual adjoint representation, not just matrix tangent spaces. The comparison uses
{name}`TauCeti.SpecialLinear.cotangentDualLieEquivSl`, Cartier smoothness of centralizers, and the
general adjoint orbit dimension theorem. All dimension equations are additive. The orbit formulas
include size zero; the zero-size centralizer is treated separately.

## References

* D. H. Collingwood and W. M. McGovern, _Nilpotent Orbits in Semisimple Lie Algebras_,
  §6.1, for the centralizer and orbit dimension formulas in type A.
-/

public section

open Matrix Module LieAlgebra

namespace TauCeti.SpecialLinear

universe u

variable {k : Type u} [Field k] {n : ℕ}

/-- The dimension of the scheme-theoretic centralizer in $`\operatorname{SL}_n` equals the dimension
of its trace-zero matrix Lie centralizer. -/
theorem ringKrullDim_quotient_centralizerHopfIdeal_eq_finrank_ker_ad_sl [CharZero k]
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n))) :
    ringKrullDim (coordinateHopfAlgebra k n ⧸
        (centralizerHopfIdeal (coordinateHopfAlgebra k n) x).toIdeal) =
      finrank k (LinearMap.ker
        (ad k (LieAlgebra.SpecialLinear.sl (Fin n) k) (cotangentDualLieEquivSl n x))) := by
  rw [ringKrullDim_quotient_centralizerHopfIdeal,
    ← (cotangentDualLieEquivSl n).finrank_ker_ad_apply x]

/-- The scheme-theoretic centralizer of a nilpotent element of
$`\operatorname{Lie}(\operatorname{SL}_n)` has dimension $`\sum_j (\lambda'_j)^2 - 1`. Positive size
is necessary for the subtraction of one. -/
theorem ringKrullDim_quotient_centralizerHopfIdeal_add_one_eq_sum_sq_conjugate_parts
    [CharZero k] (hn : n ≠ 0)
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)))
    (hx : IsNilpotent (toLinAlgEquiv'
      (cotangentDualLieEquivSl n x : Matrix (Fin n) (Fin n) k))) :
    ringKrullDim (coordinateHopfAlgebra k n ⧸
        (centralizerHopfIdeal (coordinateHopfAlgebra k n) x).toIdeal) + 1 =
      (((End.jordanPartition (toLinAlgEquiv'
        (cotangentDualLieEquivSl n x : Matrix (Fin n) (Fin n) k)) hx).conjugate.parts.map
          (· ^ 2)).sum : ℕ) := by
  rw [ringKrullDim_quotient_centralizerHopfIdeal_eq_finrank_ker_ad_sl]
  exact_mod_cast finrank_ker_ad_sl_add_one_eq_sum_sq_conjugate_parts
    (by simpa using hn) (cotangentDualLieEquivSl n x) hx

/-- The zero-size special linear group has zero-dimensional centralizers. -/
@[simp]
theorem ringKrullDim_quotient_centralizerHopfIdeal_zero [CharZero k]
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k 0))) :
    ringKrullDim (coordinateHopfAlgebra k 0 ⧸
      (centralizerHopfIdeal (coordinateHopfAlgebra k 0) x).toIdeal) = 0 := by
  rw [ringKrullDim_quotient_centralizerHopfIdeal_eq_finrank_ker_ad_sl]
  simp [Module.finrank_eq_zero_of_subsingleton]

private theorem jordanPartition_cotangentDualLieEquivSl_zero
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k 0)))
    (hx : IsNilpotent (toLinAlgEquiv'
      (cotangentDualLieEquivSl 0 x : Matrix (Fin 0) (Fin 0) k))) :
    End.jordanPartition (toLinAlgEquiv'
      (cotangentDualLieEquivSl 0 x : Matrix (Fin 0) (Fin 0) k)) hx =
        Nat.Partition.indiscrete _ := by
  have : Subsingleton (Nat.Partition (finrank k (Fin 0 → k))) := by
    simpa using (inferInstance : Subsingleton (Nat.Partition 0))
  exact Subsingleton.elim _ _

section Orbit

attribute [local instance] Derivation.adjointComodule Comodule.prodTrivial

variable [CharZero k] [IsAlgClosed k]

/-- The dimension of an adjoint orbit in $`\operatorname{SL}_n` equals the rank of the adjoint map
on its trace-zero matrix Lie algebra. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_eq_finrank_range_ad_sl
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n))) :
    topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap
        (H := coordinateHopfAlgebra k n)
        ((x, 1) : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)) × k)
        (Module.isUnimodular_mk_one x))) =
      finrank k (LinearMap.range
        (ad k (LieAlgebra.SpecialLinear.sl (Fin n) k) (cotangentDualLieEquivSl n x))) := by
  rw [topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range_ad,
    ← (cotangentDualLieEquivSl n).finrank_range_ad_apply x]

/-- The actual adjoint orbit of a nilpotent element of $`\operatorname{Lie}(\operatorname{SL}_n)`
has dimension $`n^2 - \sum_j (\lambda'_j)^2`. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_add_sum_sq_conjugate_parts
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)))
    (hx : IsNilpotent (toLinAlgEquiv'
      (cotangentDualLieEquivSl n x : Matrix (Fin n) (Fin n) k))) :
    topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap
        (H := coordinateHopfAlgebra k n)
        ((x, 1) : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)) × k)
        (Module.isUnimodular_mk_one x))) +
      (((End.jordanPartition (toLinAlgEquiv'
        (cotangentDualLieEquivSl n x : Matrix (Fin n) (Fin n) k)) hx).conjugate.parts.map
          (· ^ 2)).sum : ℕ) = n ^ 2 := by
  rw [topologicalKrullDim_range_projectiveOrbitMap_eq_finrank_range_ad_sl]
  norm_cast
  by_cases hn : n = 0
  · subst n
    simpa [Module.finrank_eq_zero_of_subsingleton] using
      finrank_range_ad_sl_add_sum_sq_conjugate_parts_le (cotangentDualLieEquivSl 0 x) hx
  · simpa only [Fintype.card_fin] using finrank_range_ad_sl_add_sum_sq_conjugate_parts
      (by simpa using hn) (cotangentDualLieEquivSl n x) hx

/-- The adjoint orbit of a nilpotent element in $`\operatorname{SL}_n` has dimension at most
$`n^2 - n`. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_add_le
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)))
    (hx : IsNilpotent (toLinAlgEquiv'
      (cotangentDualLieEquivSl n x : Matrix (Fin n) (Fin n) k))) :
    topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap
        (H := coordinateHopfAlgebra k n)
        ((x, 1) : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)) × k)
        (Module.isUnimodular_mk_one x))) + n ≤ n ^ 2 := by
  rw [topologicalKrullDim_range_projectiveOrbitMap_eq_finrank_range_ad_sl]
  norm_cast
  simpa only [Fintype.card_fin] using
    finrank_range_ad_sl_add_card_le (cotangentDualLieEquivSl n x) hx

/-- The regular Jordan type $`(n)` is characterized by adjoint orbit dimension $`n^2 - n`. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_add_eq_iff
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)))
    (hx : IsNilpotent (toLinAlgEquiv'
      (cotangentDualLieEquivSl n x : Matrix (Fin n) (Fin n) k))) :
    topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap
        (H := coordinateHopfAlgebra k n)
        ((x, 1) : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)) × k)
        (Module.isUnimodular_mk_one x))) + n = n ^ 2 ↔
      End.jordanPartition (toLinAlgEquiv'
        (cotangentDualLieEquivSl n x : Matrix (Fin n) (Fin n) k)) hx =
          Nat.Partition.indiscrete _ := by
  rw [topologicalKrullDim_range_projectiveOrbitMap_eq_finrank_range_ad_sl]
  norm_cast
  by_cases hn : n = 0
  · subst n
    simp [Module.finrank_eq_zero_of_subsingleton, jordanPartition_cotangentDualLieEquivSl_zero x hx]
  · simpa only [Fintype.card_fin] using finrank_range_ad_sl_add_card_eq_iff
      (by simpa using hn) (cotangentDualLieEquivSl n x) hx

/-- Away from the regular Jordan type, a nilpotent adjoint orbit in $`\operatorname{SL}_n` has
dimension at most $`n^2 - n - 2`. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_add_add_two_le
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)))
    (hx : IsNilpotent (toLinAlgEquiv'
      (cotangentDualLieEquivSl n x : Matrix (Fin n) (Fin n) k)))
    (hreg : End.jordanPartition (toLinAlgEquiv'
      (cotangentDualLieEquivSl n x : Matrix (Fin n) (Fin n) k)) hx ≠
        Nat.Partition.indiscrete _) :
    topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap
        (H := coordinateHopfAlgebra k n)
        ((x, 1) : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)) × k)
        (Module.isUnimodular_mk_one x))) + n + 2 ≤ n ^ 2 := by
  rw [topologicalKrullDim_range_projectiveOrbitMap_eq_finrank_range_ad_sl]
  norm_cast
  simpa only [Fintype.card_fin] using
    finrank_range_ad_sl_add_card_add_two_le (cotangentDualLieEquivSl n x) hx hreg

/-- The subregular Jordan type $`(n - 1, 1)` is characterized by adjoint orbit dimension
$`n^2 - n - 2`. The equivalence has no solutions at sizes zero and one. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_add_add_two_eq_iff
    (x : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)))
    (hx : IsNilpotent (toLinAlgEquiv'
      (cotangentDualLieEquivSl n x : Matrix (Fin n) (Fin n) k))) :
    topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap
        (H := coordinateHopfAlgebra k n)
        ((x, 1) : Module.Dual k (Bialgebra.CotangentSpace k (coordinateHopfAlgebra k n)) × k)
        (Module.isUnimodular_mk_one x))) + n + 2 = n ^ 2 ↔
      (End.jordanPartition (toLinAlgEquiv'
        (cotangentDualLieEquivSl n x : Matrix (Fin n) (Fin n) k)) hx).parts = {n - 1, 1} := by
  rw [topologicalKrullDim_range_projectiveOrbitMap_eq_finrank_range_ad_sl]
  norm_cast
  by_cases hn : n = 0
  · subst n
    simp [Module.finrank_eq_zero_of_subsingleton, jordanPartition_cotangentDualLieEquivSl_zero x hx,
      Nat.Partition.indiscrete, Multiset.filter_singleton]
  · simpa only [Fintype.card_fin] using finrank_range_ad_sl_add_card_add_two_eq_iff
      (by simpa using hn) (cotangentDualLieEquivSl n x) hx

end Orbit

end TauCeti.SpecialLinear
