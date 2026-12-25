/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Order.Grade.Operator
public import TauCeti.Order.Peck.Basic

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Lie.Sl2.Lefschetz
import TauCeti.Order.Peck.Stanley
import scripts.DocRoles

set_option doc.verso true

/-!
# Proctor structures

A _Proctor structure_ of total rank $`R` on a finite $`\mathbb{N}`-graded order $`\alpha` is a pair
$`(U, D)` of linear operators on $`\alpha \to K`, with $`U` order-raising and $`D` order-lowering,
whose commutator $`U \cdot D - D \cdot U` is the grading operator
$`\operatorname{gradeOp}(K, \alpha, R)`, multiplying {name}`Pi.single` of $`x` and $`1` by
$`2 \cdot \operatorname{grade}(\mathbb{N}, x) - R`. Proctor showed that such a pair turns the order
into a representation of $`sl_2` compatible with the grading, and that the hard-Lefschetz property
of $`sl_2`-representations then makes the order Peck. Over a field of characteristic zero, this file
applies Stanley's criterion to conclude that the order is Peck.

Together with the two commutation relations of {module}`TauCeti.Order.Grade.Operator`, which hold
for any raising and any lowering operator, the defining relation says that
$`(\operatorname{gradeOp}(K, \alpha, R), U, D)` satisfies the commutation relations of an
$`sl_2`-triple, and is one in Mathlib's sense, {name}`IsSl2Triple`, whenever
$`\operatorname{gradeOp}(K, \alpha, R) \ne 0`. Here the ring {name}`Module.End` of $`K`-linear
endomorphisms of $`\alpha \to K` is regarded as a Lie ring through the commutator bracket
{name}`LieRing.ofAssociativeRing`.

Over a field of characteristic zero the three relations are the hypotheses of the bijectivity
theorem {name}`TauCeti.Sl2.bijOn_e_pow_eigenspace_neg`, and the eigenspaces of
$`\operatorname{gradeOp}(K, \alpha, R)` are the submodules
$`\operatorname{piDegreePiece}(K, (\_ \mapsto K), \operatorname{grade}(\mathbb{N}), i)` of vectors
supported on a single level, the spans of the levels. So for $`2 i \le R` the power $`U^{R - 2 i}`
maps the span of level $`i` bijectively onto the span of level $`R - i`, which is the hypothesis of
Stanley's criterion for the Peck property; and every element has grade at most $`R`, since the level
of a larger grade $`g` would be in bijection with the empty level $`R - g`.

## Main definitions

* {forward}`Module.End.IsProctorStructure` of $`U`, $`D` and $`R`: $`U` is order-raising, $`D` is
  order-lowering, and $`U \cdot D - D \cdot U = \operatorname{gradeOp}(K, \alpha, R)`.

## Main results

* {forward}`Module.End.IsProctorStructure.isSl2Triple`: a Proctor structure with nonzero grading
  operator is an $`sl_2`-triple $`(\operatorname{gradeOp}(K, \alpha, R), U, D)`.
* {forward}`Module.End.IsProctorStructure.bijOn_pow_piDegreePiece`: for $`2 i \le R`, $`U^{R - 2 i}`
  maps the span of level $`i` bijectively onto the span of level $`R - i`.
* {forward}`Module.End.IsProctorStructure.grade_le`: over a domain of characteristic zero, the total
  rank of a Proctor structure bounds every grade.
* {forward}`Module.End.IsProctorStructure.isPeck`: a finite graded preorder with a Proctor structure
  over a field of characteristic zero is Peck.

## References

* R. A. Proctor, _Representations of sl(2, ℂ) on posets and the Sperner property_, SIAM J.
  Algebraic Discrete Methods 3 (1982), 275–280.
* R. P. Stanley, _Weyl groups, the hard Lefschetz theorem, and the Sperner property_, SIAM J.
  Algebraic Discrete Methods 1 (1980), 168–184.
-/

public section

open TauCeti

variable {K α : Type*}

namespace Module.End

section CommRing

variable [CommRing K] [Preorder α] [GradeOrder ℕ α] [DecidableEq α]

/-- A _Proctor structure_ of total rank {lean}`R` on the graded order {lean}`α` is a pair of
operators $`(U, D)` on $`\alpha \to K` such that {lean}`U` is order-raising, {lean}`D` is
order-lowering, and the commutator $`U \cdot D - D \cdot U` is the grading operator
{lean}`gradeOp K α R`. -/
structure IsProctorStructure (U D : Module.End K (α → K)) (R : ℕ) : Prop where
  /-- The first operator is order-raising. -/
  isOrderRaising : U.IsOrderRaising
  /-- The second operator is order-lowering. -/
  isOrderLowering : D.IsOrderLowering
  /-- The commutator of the two operators is the grading operator of total rank {lean}`R`. -/
  mul_sub_mul : U * D - D * U = gradeOp K α R

variable [Finite α] {U D : Module.End K (α → K)} {R : ℕ}

section Sl2

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Proctor structure $`(U, D)` of total rank {lean}`R` whose grading operator
{lean}`gradeOp K α R` is nonzero is an $`sl_2`-triple {lean}`(gradeOp K α R, U, D)` for the
commutator Lie ring structure on {lean}`Module.End K (α → K)`. -/
theorem IsProctorStructure.isSl2Triple (h : U.IsProctorStructure D R) (hR : gradeOp K α R ≠ 0) :
    IsSl2Triple (gradeOp K α R) U D where
  h_ne_zero := hR
  lie_e_f := by rw [LieRing.of_associative_ring_bracket, h.mul_sub_mul]
  lie_h_e_nsmul := by
    rw [LieRing.of_associative_ring_bracket, h.isOrderRaising.gradeOp_mul_sub_mul]
  lie_h_f_nsmul := by
    rw [LieRing.of_associative_ring_bracket, h.isOrderLowering.gradeOp_mul_sub_mul]

end Sl2

/-- Over a domain of characteristic zero, the total rank of a Proctor structure bounds the grade
of every element. -/
theorem IsProctorStructure.grade_le [IsDomain K] [CharZero K] (h : U.IsProctorStructure D R)
    (x : α) : grade ℕ x ≤ R := by
  by_contra! hx
  set k := 2 * grade ℕ x - R
  have hk : (k : K) = 2 * grade ℕ x - R := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  -- The basis vector of `x` is a `k`-eigenvector of the grading operator, on which `D ^ k` is
  -- injective.
  have hx1 : Pi.single x 1 ∈ (gradeOp K α R).eigenspace (k : K) :=
    mem_eigenspace_gradeOp_iff.2 fun y hy ↦ by
      obtain rfl : y = x := by_contra fun hyx ↦ hy (Pi.single_eq_of_ne hyx 1)
      rw [hk]
  -- But `D ^ k` sends it to the `(-k)`-eigenspace, which is zero: no grade `g'` satisfies
  -- `2 g' - R = R - 2 g`.
  have hD := Sl2.f_pow_apply_mem_eigenspace (h.isOrderLowering.gradeOp_mul_sub_mul R) hx1 k
  have h0 : (D ^ k) (Pi.single x 1) = 0 := funext fun y ↦ by_contra fun hy ↦ by
    have hy := mem_eigenspace_gradeOp_iff.1 hD y hy
    rw [hk] at hy
    have : ((2 * grade ℕ y + 2 * grade ℕ x : ℕ) : K) = ((2 * R : ℕ) : K) := by
      push_cast
      linear_combination hy
    have := Nat.cast_injective this
    omega
  have h1 := Sl2.injOn_f_pow_eigenspace (h.isOrderRaising.gradeOp_mul_sub_mul R)
    (h.isOrderLowering.gradeOp_mul_sub_mul R) h.mul_sub_mul le_rfl hx1 (zero_mem _)
    (h0.trans (map_zero _).symm)
  exact one_ne_zero (Pi.single_eq_zero_iff.1 h1)

end CommRing

section Field

variable [Field K] [CharZero K] [Preorder α] [GradeOrder ℕ α] [DecidableEq α] [Finite α]
  {U D : Module.End K (α → K)} {R : ℕ}

/-- *Proctor structures satisfy Stanley's hypothesis.* If $`(U, D)` is a Proctor structure of total
rank {lean}`R` over a field of characteristic zero and $`2 i \le R`, then $`U^{R - 2 i}` maps the
vectors supported on the level of grade {lean}`i` bijectively onto the vectors supported on the
level of grade $`R - i`. -/
theorem IsProctorStructure.bijOn_pow_piDegreePiece (h : U.IsProctorStructure D R) {i : ℕ}
    (hi : 2 * i ≤ R) :
    Set.BijOn (U ^ (R - 2 * i)) (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) i : Set (α → K))
      (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) (R - i)) := by
  have hbij := Sl2.bijOn_e_pow_eigenspace_neg (h.isOrderRaising.gradeOp_mul_sub_mul R)
    (h.isOrderLowering.gradeOp_mul_sub_mul R) h.mul_sub_mul (R - 2 * i)
  rwa [show -((R - 2 * i : ℕ) : K) = 2 * i - R by push_cast [hi]; ring,
    show ((R - 2 * i : ℕ) : K) = 2 * (R - i : ℕ) - R by
      push_cast [hi, show i ≤ R by omega]; ring,
    eigenspace_gradeOp, eigenspace_gradeOp] at hbij

omit [Finite α] in
/-- *Proctor's criterion.* A finite graded preorder with a Proctor structure of total rank
{lean}`R` over a field of characteristic zero is Peck with rank bound {lean}`R`. -/
theorem IsProctorStructure.isPeck [Fintype α] (h : U.IsProctorStructure D R) : IsPeck α R :=
  h.isOrderRaising.isPeck_of_bijOn h.grade_le h.bijOn_pow_piDegreePiece

end Field

end Module.End
