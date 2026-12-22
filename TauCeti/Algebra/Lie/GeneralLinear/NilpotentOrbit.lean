/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Finrank
public import TauCeti.LinearAlgebra.End.Nilpotent.Centralizer
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Combinatorics.Enumerative.Partition.ColumnSquares
import scripts.DocRoles

set_option doc.verso true

/-!
# Dimensions of nilpotent orbits in $`\operatorname{gl}(n)` and $`\operatorname{sl}(n)`

Let $`x : \operatorname{Matrix}(n, n, K)` be a nilpotent matrix with Jordan partition $`\lambda`,
and write $`\lambda'` for the conjugate partition. In $`\operatorname{gl}(n, K)`, the centralizer
$`\ker(\operatorname{ad}(x))` has dimension $`\sum_j (\lambda'_j)^2`, so the tangent space
$`[\operatorname{gl}(n, K), x]` to the adjoint orbit of $`x` has dimension
$`n^2 - \sum_j (\lambda'_j)^2` over every field.

For $`x \in sl n K`, when the size of the matrices is nonzero in $`K`, the centralizer of $`x` in
$`\operatorname{sl}(n, K)` has dimension $`\sum_j (\lambda'_j)^2 - 1`, so the tangent space
$`[\operatorname{sl}(n, K), x]` to the adjoint orbit of $`x` has dimension
$`n^2 - \sum_j (\lambda'_j)^2`. Over every field this is an upper bound, because
$`[\operatorname{sl}(n, K), x]` lies in $`[\operatorname{gl}(n, K), x]`.

Over every field, the tangent space has dimension at most $`n^2 - n`, and at most $`n^2 - n - 2`
away from the regular Jordan type $`(n)`. When the size of the matrices is nonzero in $`K`, the
regular Jordan type gives exactly $`n^2 - n`. Under the same assumption, for $`n \ge 2` the next
largest dimension is $`n^2 - n - 2`, attained exactly at the subregular type $`(n - 1, 1)`.

All statements are written additively, so no truncated subtraction occurs. The Jordan partition
is that of the endomorphism $`\operatorname{toLinAlgEquiv'}(x)` of $`n \to K`.

## Main results

* {forward}`Matrix.finrank_ker_ad_eq_sum_sq_conjugate_parts`: the centralizer dimension in
  $`\operatorname{gl}(n)`.
* {forward}`Matrix.finrank_range_ad_add_sum_sq_conjugate_parts`: the dimension of
  $`[\operatorname{gl}(n, K), x]`.
* {forward}`TauCeti.finrank_ker_ad_sl_add_one_eq_sum_sq_conjugate_parts`: the centralizer dimension
  in $`\operatorname{sl}(n)`.
* {forward}`TauCeti.finrank_range_ad_sl_add_sum_sq_conjugate_parts`: the dimension of
  $`[\operatorname{sl}(n, K), x]`.
* {forward}`TauCeti.finrank_range_ad_sl_add_sum_sq_conjugate_parts_le`: the upper bound over every
  field.
* {forward}`TauCeti.finrank_range_ad_sl_add_card_eq_iff`: the regular Jordan type $`(n)`.
* {forward}`TauCeti.finrank_range_ad_sl_add_card_add_two_eq_iff`: the subregular Jordan type
  $`(n - 1, 1)`.

## References

* D. H. Collingwood and W. M. McGovern, _Nilpotent Orbits in Semisimple Lie Algebras_, §6.1:
  dimensions of nilpotent orbits in $`\operatorname{gl}(n)` and $`\operatorname{sl}(n)` from the
  conjugate partition.
-/

public section

open LieAlgebra Matrix Module Module.End

-- As in `Mathlib/Algebra/Lie/Matrix.lean`, matrices are a Lie ring only through a local instance.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- *The centralizer of a nilpotent matrix in $`\operatorname{gl}(n)`.* The kernel of
{forward_lean}`ad x` on all matrices has dimension $`\sum_j (\lambda'_j)^2`, where $`\lambda'` is
the conjugate of the Jordan partition of {lean}`x`. -/
theorem finrank_ker_ad_eq_sum_sq_conjugate_parts (x : Matrix n n K)
    (hx : IsNilpotent (toLinAlgEquiv' x)) :
    finrank K (LinearMap.ker (ad K (Matrix n n K) x)) =
      ((jordanPartition (toLinAlgEquiv' x) hx).conjugate.parts.map (· ^ 2)).sum := by
  rw [ker_ad_eq_centralizer, Subalgebra.finrank_toSubmodule,
    finrank_centralizer_eq_sum_sq_conjugate_jordanPartition]

/-- *The dimension of a nilpotent orbit in $`\operatorname{gl}(n)`.* The tangent space
$`[\operatorname{gl}(n, K), x]` to the adjoint orbit of a nilpotent matrix {lean}`x` has dimension
$`n^2 - \sum_j (\lambda'_j)^2`, where $`\lambda'` is the conjugate of the Jordan partition of
{lean}`x`. -/
theorem finrank_range_ad_add_sum_sq_conjugate_parts (x : Matrix n n K)
    (hx : IsNilpotent (toLinAlgEquiv' x)) :
    finrank K (LinearMap.range (ad K (Matrix n n K) x)) +
        ((jordanPartition (toLinAlgEquiv' x) hx).conjugate.parts.map (· ^ 2)).sum =
      Fintype.card n ^ 2 := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (ad K (Matrix n n K) x)
  rw [x.finrank_ker_ad_eq_sum_sq_conjugate_parts hx, finrank_matrix, finrank_self,
    mul_one, ← sq] at hrank
  exact hrank

end Matrix

namespace TauCeti

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- *The centralizer of a nilpotent matrix in $`\operatorname{sl}(n)`.* If the size of the matrices
is nonzero in {lean}`K`, the centralizer of a nilpotent $`x \in sl n K` has dimension
$`\sum_j (\lambda'_j)^2 - 1`, where $`\lambda'` is the conjugate of the Jordan partition of
{lean}`x`. -/
theorem finrank_ker_ad_sl_add_one_eq_sum_sq_conjugate_parts (hn : (Fintype.card n : K) ≠ 0)
    (x : SpecialLinear.sl n K) (hx : IsNilpotent (toLinAlgEquiv' (x : Matrix n n K))) :
    finrank K (LinearMap.ker (ad K (SpecialLinear.sl n K) x)) + 1 =
      ((jordanPartition (toLinAlgEquiv' (x : Matrix n n K)) hx).conjugate.parts.map
        (· ^ 2)).sum := by
  rw [finrank_ker_ad_sl_add_one hn,
    (x : Matrix n n K).finrank_ker_ad_eq_sum_sq_conjugate_parts hx]

/-- *The dimension of a nilpotent orbit in $`\operatorname{sl}(n)`.* If the size of the matrices is
nonzero in {lean}`K`, the tangent space $`[\operatorname{sl}(n, K), x]` to the adjoint orbit of a
nilpotent {lean}`x` has dimension $`n^2 - \sum_j (\lambda'_j)^2`, where $`\lambda'` is the conjugate
of the Jordan partition of {lean}`x`. -/
theorem finrank_range_ad_sl_add_sum_sq_conjugate_parts (hn : (Fintype.card n : K) ≠ 0)
    (x : SpecialLinear.sl n K) (hx : IsNilpotent (toLinAlgEquiv' (x : Matrix n n K))) :
    finrank K (LinearMap.range (ad K (SpecialLinear.sl n K) x)) +
        ((jordanPartition (toLinAlgEquiv' (x : Matrix n n K)) hx).conjugate.parts.map
          (· ^ 2)).sum =
      Fintype.card n ^ 2 := by
  have : Nonempty n := Fintype.card_pos_iff.mp <| Nat.pos_of_ne_zero fun h => hn (by simp [h])
  have hker := finrank_ker_ad_sl_add_one_eq_sum_sq_conjugate_parts hn x hx
  have hrank := LinearMap.finrank_range_add_finrank_ker (ad K (SpecialLinear.sl n K) x)
  have hsl := finrank_sl_add_one K n
  omega

/-- Over every field, the tangent space $`[\operatorname{sl}(n, K), x]` to the adjoint orbit of a
nilpotent {lean}`x` has dimension at most $`n^2 - \sum_j (\lambda'_j)^2`, where $`\lambda'` is the
conjugate of the Jordan partition of {lean}`x`. Equality holds when the size of the matrices is
nonzero in {lean}`K` ({name}`finrank_range_ad_sl_add_sum_sq_conjugate_parts`). -/
theorem finrank_range_ad_sl_add_sum_sq_conjugate_parts_le
    (x : SpecialLinear.sl n K) (hx : IsNilpotent (toLinAlgEquiv' (x : Matrix n n K))) :
    finrank K (LinearMap.range (ad K (SpecialLinear.sl n K) x)) +
        ((jordanPartition (toLinAlgEquiv' (x : Matrix n n K)) hx).conjugate.parts.map
          (· ^ 2)).sum ≤
      Fintype.card n ^ 2 := by
  -- `[sl n K, x]` lies in `[gl n K, x]`, which has dimension `n² - ∑ⱼ (λ'ⱼ)²`.
  have hle : (LinearMap.range (ad K (SpecialLinear.sl n K) x)).map
      ((SpecialLinear.sl n K).incl : SpecialLinear.sl n K →ₗ[K] Matrix n n K) ≤
        LinearMap.range (ad K (Matrix n n K) (x : Matrix n n K)) := by
    rw [← LinearMap.range_comp, ← LieSubalgebra.ad_comp_incl_eq]
    exact LinearMap.range_comp_le_range _ _
  have hincl : ((SpecialLinear.sl n K).incl : SpecialLinear.sl n K →ₗ[K] Matrix n n K) =
      (SpecialLinear.sl n K).toSubmodule.subtype :=
    LinearMap.ext fun y => by
      rw [LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, Submodule.subtype_apply]
  have hmono := Submodule.finrank_mono hle
  rw [hincl, Submodule.finrank_map_subtype_eq] at hmono
  exact (Nat.add_le_add_right hmono _).trans
    ((x : Matrix n n K).finrank_range_ad_add_sum_sq_conjugate_parts hx).le

/-- For a nilpotent $`x \in sl n K`, the tangent space $`[\operatorname{sl}(n, K), x]` has dimension
at most $`n^2 - n`. -/
theorem finrank_range_ad_sl_add_card_le
    (x : SpecialLinear.sl n K) (hx : IsNilpotent (toLinAlgEquiv' (x : Matrix n n K))) :
    finrank K (LinearMap.range (ad K (SpecialLinear.sl n K) x)) + Fintype.card n ≤
      Fintype.card n ^ 2 := by
  have h := finrank_range_ad_sl_add_sum_sq_conjugate_parts_le x hx
  have hle :=
    (jordanPartition (toLinAlgEquiv' (x : Matrix n n K)) hx).conjugate.le_sum_pow_parts two_ne_zero
  have hcard := Module.finrank_fintype_fun_eq_card (R := K) (η := n)
  omega

/-- *The regular nilpotent orbit in $`\operatorname{sl}(n)`.* When the size of the matrices is
nonzero in {lean}`K`, the tangent space $`[\operatorname{sl}(n, K), x]` of a nilpotent {lean}`x` has
the maximal dimension $`n^2 - n` exactly when the Jordan partition of {lean}`x` is the one-row
partition $`(n)`. -/
theorem finrank_range_ad_sl_add_card_eq_iff (hn : (Fintype.card n : K) ≠ 0)
    (x : SpecialLinear.sl n K) (hx : IsNilpotent (toLinAlgEquiv' (x : Matrix n n K))) :
    finrank K (LinearMap.range (ad K (SpecialLinear.sl n K) x)) + Fintype.card n =
        Fintype.card n ^ 2 ↔
      jordanPartition (toLinAlgEquiv' (x : Matrix n n K)) hx = Nat.Partition.indiscrete _ := by
  have h := finrank_range_ad_sl_add_sum_sq_conjugate_parts hn x hx
  have hcard := Module.finrank_fintype_fun_eq_card (R := K) (η := n)
  rw [← Nat.Partition.sum_pow_conjugate_parts_eq_self_iff _ (by decide : 2 ≠ 1)]
  omega

/-- Away from the regular Jordan type, the tangent space $`[\operatorname{sl}(n, K), x]` of a
nilpotent {lean}`x` has dimension at most $`n^2 - n - 2`. -/
theorem finrank_range_ad_sl_add_card_add_two_le
    (x : SpecialLinear.sl n K) (hx : IsNilpotent (toLinAlgEquiv' (x : Matrix n n K)))
    (hreg : jordanPartition (toLinAlgEquiv' (x : Matrix n n K)) hx ≠ Nat.Partition.indiscrete _) :
    finrank K (LinearMap.range (ad K (SpecialLinear.sl n K) x)) + Fintype.card n + 2 ≤
      Fintype.card n ^ 2 := by
  have h := finrank_range_ad_sl_add_sum_sq_conjugate_parts_le x hx
  have hle := Nat.Partition.add_two_pow_le_sum_pow_conjugate_parts_add_two _ two_ne_zero hreg
  have hcard := Module.finrank_fintype_fun_eq_card (R := K) (η := n)
  omega

/-- *The subregular nilpotent orbit in $`\operatorname{sl}(n)`.* When the size of the matrices is
nonzero in {lean}`K`, the tangent space $`[\operatorname{sl}(n, K), x]` of a nilpotent {lean}`x` has
dimension two less than in the regular case exactly when the Jordan partition of {lean}`x` is
$`(n - 1, 1)`. Neither condition holds for $`n < 2`. -/
theorem finrank_range_ad_sl_add_card_add_two_eq_iff (hn : (Fintype.card n : K) ≠ 0)
    (x : SpecialLinear.sl n K) (hx : IsNilpotent (toLinAlgEquiv' (x : Matrix n n K))) :
    finrank K (LinearMap.range (ad K (SpecialLinear.sl n K) x)) + Fintype.card n + 2 =
        Fintype.card n ^ 2 ↔
      (jordanPartition (toLinAlgEquiv' (x : Matrix n n K)) hx).parts =
        {Fintype.card n - 1, 1} := by
  have h := finrank_range_ad_sl_add_sum_sq_conjugate_parts hn x hx
  have hcard := Module.finrank_fintype_fun_eq_card (R := K) (η := n)
  -- Only the size inside the multiset `{n - 1, 1}` is rewritten, not the partition's type.
  have hparts : ({finrank K (n → K) - 1, 1} : Multiset ℕ) = {Fintype.card n - 1, 1} := by
    rw [hcard]
  rw [← hparts, ← Nat.Partition.sum_pow_conjugate_parts_add_two_eq_iff _ (by decide : 2 ≠ 1)]
  omega

end TauCeti
