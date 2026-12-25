/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
import TauCeti.Data.Matrix.Basic
import TauCeti.Data.Matrix.Commute
import scripts.DocRoles

set_option doc.verso true

/-!
# Weyl elements of the split unitary group

Let $`R` be a commutative ring with involution and $`G_T` the unitary group of the split form
{name}`TauCeti.splitGram` of $`\varrho` and $`T` on the basis
$`e_0, \ldots, e_{\varrho-1}, x_i \ (i \in \kappa), z, e^*_0, \ldots, e^*_{\varrho-1}`. Write
$`\delta_j(\gamma)` for the leading principal minor of order $`j` of the frame Gram matrix
({name}`Matrix.frameMinor` of $`T`, $`\gamma` and $`j`). This file defines the Weyl elements $`w_p`
({forward}`TauCeti.splitWeylElement`), which exchange $`e_a` and $`e^*_a` up to units for $`a < l`,
and proves that they have $`\delta_j(w_p) = p_0 \cdots p_{j-1}` for $`j \le l \le \varrho` and
commute with $`H_l`, together with the other properties of $`w_p` relative to the floor groups of
{module}`TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic` that a Bruhat
decomposition of $`G_T` rests on.

## Main definitions

* {forward}`TauCeti.splitWeylElement` of $`l`, $`p` and $`T`: the Weyl element $`w_p` with
  $`e_a \mapsto p_a e^*_a` and $`e^*_a \mapsto (\operatorname{star}(p_a))^{-1} e_a` for $`a < l`,
  fixing the other basis vectors.
* {forward}`TauCeti.splitWeylRatio` of $`l`, $`p` and $`q`: the diagonal of $`w_q^{-1} w_p`.

## Main results

* {forward}`TauCeti.frameMinor_splitWeylElement`, {forward}`TauCeti.commute_splitWeylElement`: the
  leading principal minors of the frame Gram matrix of $`w_p`, and $`w_p` commutes with $`H_l`;
  {forward}`TauCeti.splitWeylElement_inv`: $`w_p^{-1} = w_{\operatorname{star}(p)}`;
  {forward}`TauCeti.splitWeylElement_congr`: $`w_p` depends only on the $`p_a` with $`a < l`;
  {forward}`TauCeti.inv_splitWeylElement_mul_splitWeylElement_succ_mem_floorFixingSubgroup`,
  {forward}`TauCeti.inv_splitWeylElement_mul_splitWeylElement_succ_mulVec_single_inl`: the quotient
  of the Weyl elements of the first $`a` and $`a + 1` pairs fixes the floors below $`a` and sends
  $`e_a` to $`p_a e^*_a`.
* {forward}`TauCeti.coe_inv_splitWeylElement_mul_splitWeylElement`: the quotient $`w_q^{-1} w_p` of
  two Weyl elements of the first $`l` pairs is diagonal, with entries $`p_a / q_a` at $`e_a` and
  $`\operatorname{star}(q_a / p_a)` at $`e^*_a` for $`a < l`, and $`1` elsewhere.
* {forward}`TauCeti.frameMinor_inv_mul_splitWeylElement_mul_mul`: for $`u, u' \in U`,
  $`\sigma \in H_l` and $`j \le \min(l + 1, \varrho)`, $`\delta_j(u^{-1} w_p \sigma u')` is the
  product of the $`p_a`, $`a < \min(j, l)`, times the pivot $`\sigma_{e^*_l, e_l}` when
  $`j = l + 1`; {forward}`TauCeti.splitWeylElement_mul_apply_inl`: $`w_p \sigma` sends $`e_c` to
  $`p_c e^*_c` for $`c < l`.
* {forward}`TauCeti.det_submatrix_mul_splitWeylElement`: for $`s \in Q_j` and $`a < j`, the minor of
  $`s w_p` on the rows $`e^*_0, \ldots, e^*_{a-1}, i` and the columns $`e_0, \ldots, e_a` is
  $`p_0 \cdots p_a s_{i, e^*_a}`.

## References

The Weyl elements and the plan of the proofs follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean][FloorGroups] (declarations
[New.Floors.FloorGroups.weylElem][FloorGroups-207],
[New.Floors.FloorGroups.leadingMinor\_frameGram\_weylElem][FloorGroups-902],
[New.Floors.FloorGroups.commute\_weylElem][FloorGroups-773]). The leading principal minors of the
frame Gram matrix of $`w_p \sigma`, the dependence of $`w_p` on its parameters and the integrality
of $`w_p` follow the file [src/Lib/DiscreteSeries/Bruhat/BigCell.lean][BigCell] (declarations the
source's lemma on the coercion of a product with the Weyl element, the source's lemma on the frame
Gram matrix of such a product, [New.Filling.leadingMinor\_weylElem\_mul][BigCell-182], the source's
lemma that the Weyl element depends only on its first parameters,
[New.Filling.weylOn\_mem\_intGL][BigCell-253]). The quotient of two Weyl elements follows the file
[src/New/Spanning/Frames/Lengths.lean][Lengths] (declarations [New.Floors.weylRatio][Lengths-177],
[New.Floors.coe\_weylRatio][Lengths-182]). The minor of $`s w_p` on the rows
$`e^*_0, \ldots, e^*_{a-1}, i` and the columns $`e_0, \ldots, e_a` follows a step of
[New.Floors.Size.head\_prod\_mul\_dual\_mem\_ofSize][TwoGauges-307] in the file
[src/New/Spanning/Frames/TwoGauges.lean][TwoGauges] of
https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0) at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], which descends from grh-lean. For the Bruhat decomposition
and the Bessel data of a pair of unitary groups compare
* V. Platonov and A. Rapinchuk, _Algebraic groups and number theory_ (1994), §7.1;
* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012).

[FloorGroups]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean
[BigCell]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/DiscreteSeries/Bruhat/BigCell.lean
[Lengths]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Spanning/Frames/Lengths.lean
[TwoGauges]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Spanning/Frames/TwoGauges.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[FloorGroups-207]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean#L207
[FloorGroups-773]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean#L773
[FloorGroups-902]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean#L902
[BigCell-182]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/DiscreteSeries/Bruhat/BigCell.lean#L182
[BigCell-253]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/DiscreteSeries/Bruhat/BigCell.lean#L253
[Lengths-177]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Spanning/Frames/Lengths.lean#L177
[Lengths-182]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Spanning/Frames/Lengths.lean#L182
[TwoGauges-307]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Spanning/Frames/TwoGauges.lean#L307
-/

public section

open Matrix

namespace TauCeti

/-! ### Weyl elements -/

section Weyl

variable {R : Type*} [CommRing R] [StarRing R] (ϱ : ℕ) {μ : Type*} [DecidableEq μ]

/-- The matrix of the Weyl element of the first {lean}`l` hyperbolic pairs with parameters
{lean}`p`: it sends $`e_a \mapsto p_a e^*_a` and
$`e^*_a \mapsto (\operatorname{star}(p_a))^{-1} e_a` for $`a < l`, and fixes the other basis
vectors. -/
def splitWeylMatrix (l : ℕ) (p : Fin ϱ → Rˣ) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R :=
  fromBlocks (diagonal fun a ↦ if (a : ℕ) < l then 0 else 1)
    (fromCols 0 (diagonal fun a ↦ if (a : ℕ) < l then (((star (p a))⁻¹ : Rˣ) : R) else 0))
    (fromRows 0 (diagonal fun a ↦ if (a : ℕ) < l then (p a : R) else 0))
    (fromBlocks 1 0 0 (diagonal fun a ↦ if (a : ℕ) < l then 0 else 1))

variable {ϱ} (l : ℕ) (p : Fin ϱ → Rˣ)

@[simp] lemma splitWeylMatrix_inl_inl (a b : Fin ϱ) :
    splitWeylMatrix (μ := μ) ϱ l p (.inl a) (.inl b) =
      diagonal (fun a : Fin ϱ ↦ if (a : ℕ) < l then (0 : R) else 1) a b := (rfl)
@[simp] lemma splitWeylMatrix_inl_middle (a : Fin ϱ) (j : μ) :
    splitWeylMatrix ϱ l p (.inl a) (.inr (.inl j)) = 0 := (rfl)
@[simp] lemma splitWeylMatrix_inl_eStar (a b : Fin ϱ) :
    splitWeylMatrix (μ := μ) ϱ l p (.inl a) (.inr (.inr b)) =
      diagonal (fun a : Fin ϱ ↦ if (a : ℕ) < l then (((star (p a))⁻¹ : Rˣ) : R) else 0) a b :=
  (rfl)
@[simp] lemma splitWeylMatrix_middle_inl (i : μ) (b : Fin ϱ) :
    splitWeylMatrix ϱ l p (.inr (.inl i)) (.inl b) = 0 := (rfl)
@[simp] lemma splitWeylMatrix_middle_middle (i j : μ) :
    splitWeylMatrix ϱ l p (.inr (.inl i)) (.inr (.inl j)) = (1 : Matrix μ μ R) i j := (rfl)
@[simp] lemma splitWeylMatrix_middle_eStar (i : μ) (b : Fin ϱ) :
    splitWeylMatrix ϱ l p (.inr (.inl i)) (.inr (.inr b)) = 0 := (rfl)
@[simp] lemma splitWeylMatrix_eStar_inl (a b : Fin ϱ) :
    splitWeylMatrix (μ := μ) ϱ l p (.inr (.inr a)) (.inl b) =
      diagonal (fun a : Fin ϱ ↦ if (a : ℕ) < l then (p a : R) else 0) a b := (rfl)
@[simp] lemma splitWeylMatrix_eStar_middle (a : Fin ϱ) (j : μ) :
    splitWeylMatrix ϱ l p (.inr (.inr a)) (.inr (.inl j)) = 0 := (rfl)
@[simp] lemma splitWeylMatrix_eStar_eStar (a b : Fin ϱ) :
    splitWeylMatrix (μ := μ) ϱ l p (.inr (.inr a)) (.inr (.inr b)) =
      diagonal (fun a : Fin ϱ ↦ if (a : ℕ) < l then (0 : R) else 1) a b := (rfl)

/-- Outside the exchanged pairs, the column $`e_b` of the Weyl matrix is that of $`1`. -/
theorem splitWeylMatrix_apply_inl_of_not_lt {b : Fin ϱ} (hb : ¬(b : ℕ) < l) (i : SplitIndex ϱ μ) :
    splitWeylMatrix ϱ l p i (.inl b) =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i (.inl b) := by
  rcases i with a | j | a <;> simp [diagonal_apply, Matrix.one_apply] <;> grind

/-- Outside the exchanged pairs, the row $`e_a` of the Weyl matrix is that of $`1`. -/
theorem splitWeylMatrix_inl_apply_of_not_lt {a : Fin ϱ} (ha : ¬(a : ℕ) < l) (j : SplitIndex ϱ μ) :
    splitWeylMatrix ϱ l p (.inl a) j =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (.inl a) j := by
  rcases j with b | k | b <;> simp [diagonal_apply, Matrix.one_apply] <;> grind

/-- Outside the exchanged pairs, the column $`e^*_b` of the Weyl matrix is that of $`1`. -/
theorem splitWeylMatrix_apply_eStar_of_not_lt {b : Fin ϱ} (hb : ¬(b : ℕ) < l)
    (i : SplitIndex ϱ μ) :
    splitWeylMatrix ϱ l p i (.inr (.inr b)) =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i (.inr (.inr b)) := by
  rcases i with a | j | a <;> simp [diagonal_apply, Matrix.one_apply] <;> grind

/-- Outside the exchanged pairs, the row $`e^*_a` of the Weyl matrix is that of $`1`. -/
theorem splitWeylMatrix_eStar_apply_of_not_lt {a : Fin ϱ} (ha : ¬(a : ℕ) < l)
    (j : SplitIndex ϱ μ) :
    splitWeylMatrix ϱ l p (.inr (.inr a)) j =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (.inr (.inr a)) j := by
  rcases j with b | k | b <;> simp [diagonal_apply, Matrix.one_apply] <;> grind

/-- A column of the middle block of the Weyl matrix is that of $`1`. -/
theorem splitWeylMatrix_apply_middle (i : SplitIndex ϱ μ) (j : μ) :
    splitWeylMatrix ϱ l p i (.inr (.inl j)) =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i (.inr (.inl j)) := by
  rcases i with a | k | a <;> simp [Matrix.one_apply]

/-- A row of the middle block of the Weyl matrix is that of $`1`. -/
theorem splitWeylMatrix_middle_apply (i : μ) (j : SplitIndex ϱ μ) :
    splitWeylMatrix ϱ l p (.inr (.inl i)) j =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (.inr (.inl i)) j := by
  rcases j with b | k | b <;> simp [Matrix.one_apply]

/-- The conjugate transpose of the Weyl matrix is the Weyl matrix with the inverse parameters. -/
theorem star_splitWeylMatrix :
    star (splitWeylMatrix (μ := μ) ϱ l p) = splitWeylMatrix ϱ l fun a ↦ (p a)⁻¹ := by
  ext (a | i | a) (b | j | b) <;>
    simp [Matrix.star_apply, diagonal_apply, Matrix.one_apply, eq_comm, apply_ite star] <;>
    split_ifs <;> simp_all

/-- The Weyl matrix of the first {lean}`l` pairs depends only on the parameters $`p_a` with
$`a < l`. -/
theorem splitWeylMatrix_congr {q : Fin ϱ → Rˣ} (h : ∀ a : Fin ϱ, (a : ℕ) < l → p a = q a) :
    splitWeylMatrix (μ := μ) ϱ l p = splitWeylMatrix ϱ l q := by
  ext (a | i | a) (b | j | b) <;> simp only [splitWeylMatrix_inl_inl, splitWeylMatrix_inl_middle,
    splitWeylMatrix_inl_eStar, splitWeylMatrix_middle_inl, splitWeylMatrix_middle_middle,
    splitWeylMatrix_middle_eStar, splitWeylMatrix_eStar_inl, splitWeylMatrix_eStar_middle,
    splitWeylMatrix_eStar_eStar, diagonal_apply] <;> split_ifs <;> simp_all

omit [DecidableEq μ] in
/-- The diagonal of the quotient $`w_q^{-1} w_p` of two Weyl matrices of the first {lean}`l` pairs:
the entry at $`e_a` is $`p_a / q_a` and the entry at $`e^*_a` is $`\operatorname{star}(q_a / p_a)`
for $`a < l`, and every other entry is $`1`. -/
def splitWeylRatio (p q : Fin ϱ → Rˣ) : SplitIndex ϱ μ → R :=
  Sum.elim (fun a ↦ if (a : ℕ) < l then ((p a / q a : Rˣ) : R) else 1)
    (Sum.elim (fun _ ↦ 1) fun a ↦ if (a : ℕ) < l then star ((q a / p a : Rˣ) : R) else 1)

omit [DecidableEq μ] in
@[simp] lemma splitWeylRatio_inl (q : Fin ϱ → Rˣ) (a : Fin ϱ) :
    splitWeylRatio (μ := μ) l p q (.inl a) = if (a : ℕ) < l then ((p a / q a : Rˣ) : R) else 1 :=
  (rfl)
omit [DecidableEq μ] in
@[simp] lemma splitWeylRatio_middle (q : Fin ϱ → Rˣ) (i : μ) :
    splitWeylRatio l p q (.inr (.inl i)) = 1 := (rfl)
omit [DecidableEq μ] in
@[simp] lemma splitWeylRatio_eStar (q : Fin ϱ → Rˣ) (a : Fin ϱ) :
    splitWeylRatio (μ := μ) l p q (.inr (.inr a)) =
      if (a : ℕ) < l then star ((q a / p a : Rˣ) : R) else 1 := (rfl)

variable [Fintype μ]

/-- The Weyl matrix has entries in the subring if the two off-diagonal coefficients on each
exchanged hyperbolic pair belong to it. -/
theorem splitWeylMatrix_mem_matrix {𝒪 : Subring R}
    (hp : ∀ a : Fin ϱ, (a : ℕ) < l → (p a : R) ∈ 𝒪 ∧ (((star (p a))⁻¹ : Rˣ) : R) ∈ 𝒪) :
    splitWeylMatrix (μ := μ) ϱ l p ∈ 𝒪.matrix := by
  refine Subring.mem_matrix.2 fun i j ↦ ?_
  rcases i with a | i | a <;> rcases j with b | j | b <;>
    simp [diagonal_apply, Matrix.one_apply] <;> split_ifs <;> simp_all

/-- Left multiplication by the Weyl matrix, in the row $`e_a`. -/
theorem splitWeylMatrix_mul_apply_inl (M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (a : Fin ϱ)
    (k : SplitIndex ϱ μ) :
    (splitWeylMatrix (μ := μ) ϱ l p * M) (.inl a) k =
      if (a : ℕ) < l then (((star (p a))⁻¹ : Rˣ) : R) * M (.inr (.inr a)) k
      else M (.inl a) k := by
  by_cases ha : (a : ℕ) < l <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply, ha]

/-- Left multiplication by the Weyl matrix, in a row of the middle block. -/
theorem splitWeylMatrix_mul_apply_middle (M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (i : μ)
    (k : SplitIndex ϱ μ) :
    (splitWeylMatrix (μ := μ) ϱ l p * M) (.inr (.inl i)) k = M (.inr (.inl i)) k := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Left multiplication by the Weyl matrix, in the row $`e^*_a`. -/
theorem splitWeylMatrix_mul_apply_eStar (M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (a : Fin ϱ)
    (k : SplitIndex ϱ μ) :
    (splitWeylMatrix (μ := μ) ϱ l p * M) (.inr (.inr a)) k =
      if (a : ℕ) < l then (p a : R) * M (.inl a) k else M (.inr (.inr a)) k := by
  by_cases ha : (a : ℕ) < l <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply, ha]

/-- Right multiplication by the Weyl matrix, in the column $`e_b`. -/
theorem mul_splitWeylMatrix_apply_inl (M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)
    (i : SplitIndex ϱ μ) (b : Fin ϱ) :
    (M * splitWeylMatrix (μ := μ) ϱ l p) i (.inl b) =
      if (b : ℕ) < l then M i (.inr (.inr b)) * (p b : R) else M i (.inl b) := by
  by_cases hb : (b : ℕ) < l <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply, hb]

/-- Right multiplication by the Weyl matrix, in a column of the middle block. -/
theorem mul_splitWeylMatrix_apply_middle (M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)
    (i : SplitIndex ϱ μ) (j : μ) :
    (M * splitWeylMatrix (μ := μ) ϱ l p) i (.inr (.inl j)) = M i (.inr (.inl j)) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Right multiplication by the Weyl matrix, in the column $`e^*_b`. -/
theorem mul_splitWeylMatrix_apply_eStar (M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)
    (i : SplitIndex ϱ μ) (b : Fin ϱ) :
    (M * splitWeylMatrix (μ := μ) ϱ l p) i (.inr (.inr b)) =
      if (b : ℕ) < l then M i (.inl b) * (((star (p b))⁻¹ : Rˣ) : R)
      else M i (.inr (.inr b)) := by
  by_cases hb : (b : ℕ) < l <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply, hb]

/-- The Weyl matrix with the conjugate parameters is the inverse of the Weyl matrix. -/
theorem splitWeylMatrix_mul_splitWeylMatrix_star :
    splitWeylMatrix (μ := μ) ϱ l p * splitWeylMatrix ϱ l (star p) = 1 := by
  have key (a : Fin ϱ) : star (((p a)⁻¹ : Rˣ) : R) * star (p a : R) = 1 := by
    simpa using Units.inv_mul (star (p a))
  ext (a | i | a) k
  · rw [splitWeylMatrix_mul_apply_inl]
    by_cases ha : (a : ℕ) < l <;> rcases k with b | j | b <;>
      simp [ha, diagonal_apply, Matrix.one_apply, key]
  · rw [splitWeylMatrix_mul_apply_middle]
    rcases k with b | j | b <;> simp [Matrix.one_apply]
  · rw [splitWeylMatrix_mul_apply_eStar]
    by_cases ha : (a : ℕ) < l <;> rcases k with b | j | b <;>
      simp [ha, diagonal_apply, Matrix.one_apply]

/-- The Weyl matrix is an isometry of the split form, for every middle block {lean}`T`. -/
theorem star_splitWeylMatrix_mul_splitGram_mul_splitWeylMatrix (T : Matrix μ μ R) :
    star (splitWeylMatrix ϱ l p) * splitGram ϱ T * splitWeylMatrix ϱ l p = splitGram ϱ T := by
  have key (a : Fin ϱ) : star (p a : R) * star (((p a)⁻¹ : Rˣ) : R) = 1 := by
    simpa using Units.mul_inv (star (p a))
  ext (a | i | a) k
  · rw [Matrix.mul_assoc, star_splitWeylMatrix, splitWeylMatrix_mul_apply_inl,
      splitGram_mul_apply_eStar, splitGram_mul_apply_inl]
    by_cases ha : (a : ℕ) < l <;> rcases k with b | j | b <;>
      simp [ha, diagonal_apply, Matrix.one_apply, key]
  · rw [Matrix.mul_assoc, star_splitWeylMatrix, splitWeylMatrix_mul_apply_middle,
      splitGram_mul_apply_middle]
    rcases k with b | j | b <;> simp [Matrix.one_apply]
  · rw [Matrix.mul_assoc, star_splitWeylMatrix, splitWeylMatrix_mul_apply_eStar,
      splitGram_mul_apply_inl, splitGram_mul_apply_eStar]
    by_cases ha : (a : ℕ) < l <;> rcases k with b | j | b <;>
      simp [ha, diagonal_apply, Matrix.one_apply]

/-- The quotient $`w_q^{-1} w_p` of two Weyl matrices of the first {lean}`l` pairs is diagonal:
$`w_p` sends $`e_a` to $`p_a e^*_a` and $`w_q^{-1}` sends $`e^*_a` back to $`q_a^{-1} e_a`, and
similarly for $`e^*_a`. -/
theorem splitWeylMatrix_star_mul_splitWeylMatrix (q : Fin ϱ → Rˣ) :
    splitWeylMatrix (μ := μ) ϱ l (star q) * splitWeylMatrix ϱ l p =
      diagonal (splitWeylRatio l p q) := by
  ext (a | i | a) k
  · rw [splitWeylMatrix_mul_apply_inl]
    by_cases ha : (a : ℕ) < l <;> rcases k with b | j | b <;>
      simp [ha, diagonal_apply, div_eq_inv_mul]
  · rw [splitWeylMatrix_mul_apply_middle]
    rcases k with b | j | b <;> simp [diagonal_apply, Matrix.one_apply]
  · rw [splitWeylMatrix_mul_apply_eStar]
    by_cases ha : (a : ℕ) < l <;> rcases k with b | j | b <;>
      simp [ha, diagonal_apply, div_eq_mul_inv]

variable (T : Matrix μ μ R)

/-- The *Weyl element* $`w_p` of the first {lean}`l` hyperbolic pairs: the isometry with
$`e_a \mapsto p_a e^*_a` and $`e^*_a \mapsto (\operatorname{star}(p_a))^{-1} e_a` for $`a < l`,
fixing the other basis vectors. -/
def splitWeylElement : unitaryGroupOf (splitGram ϱ T) :=
  ⟨⟨splitWeylMatrix ϱ l p, splitWeylMatrix ϱ l (star p),
      splitWeylMatrix_mul_splitWeylMatrix_star l p, by
      simpa using splitWeylMatrix_mul_splitWeylMatrix_star l (star p)⟩,
    mem_unitaryGroupOf_iff.2 (star_splitWeylMatrix_mul_splitGram_mul_splitWeylMatrix l p T)⟩

@[simp]
theorem coe_splitWeylElement :
    ((splitWeylElement l p T : GL (SplitIndex ϱ μ) R) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) =
      splitWeylMatrix ϱ l p := (rfl)

/-- The inverse of the Weyl element $`w_p` is the Weyl element $`w_{\operatorname{star}(p)}`. -/
@[simp]
theorem splitWeylElement_inv : (splitWeylElement l p T)⁻¹ = splitWeylElement l (star p) T :=
  inv_eq_of_mul_eq_one_right <| Subtype.ext <| Units.ext <| by
    simpa only [Subgroup.coe_mul, Units.val_mul, coe_splitWeylElement, Subgroup.coe_one,
      Units.val_one] using splitWeylMatrix_mul_splitWeylMatrix_star l p

/-- The quotient $`w_q^{-1} w_p` of two Weyl elements of the first {lean}`l` hyperbolic pairs is the
diagonal isometry with entries $`p_a / q_a` at $`e_a` and $`\operatorname{star}(q_a / p_a)` at
$`e^*_a` for $`a < l`, and $`1` elsewhere. -/
theorem coe_inv_splitWeylElement_mul_splitWeylElement (q : Fin ϱ → Rˣ) :
    ((((splitWeylElement l q T)⁻¹ * splitWeylElement l p T : unitaryGroupOf (splitGram ϱ T)) :
        GL (SplitIndex ϱ μ) R) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) =
      diagonal (splitWeylRatio l p q) := by
  rw [splitWeylElement_inv, Subgroup.coe_mul, Units.val_mul, coe_splitWeylElement,
    coe_splitWeylElement, splitWeylMatrix_star_mul_splitWeylMatrix]

end Weyl

section WeylFloor

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The entry $`(e_a, e_b)` of $`J w_p \sigma`, for $`\sigma \in H_l` and $`a, b \le l` with
$`a, b < \varrho`: the leading block of order $`\min(l + 1, \varrho)` of the frame Gram matrix of
$`w_p \sigma` is diagonal, with the entries $`p_a` for $`a < l` and, when $`l < \varrho`, the pivot
$`\sigma_{e^*_l, e_l}` at {lean}`l`. -/
theorem splitGram_mul_splitWeylElement_mul_apply_inl_inl {l : ℕ} (p : Fin ϱ → Rˣ)
    {σ : unitaryGroupOf (splitGram ϱ T)} (hσ : σ ∈ floorFixingSubgroup ϱ T l) {a b : Fin ϱ}
    (ha : (a : ℕ) ≤ l) (hb : (b : ℕ) ≤ l) :
    (splitGram ϱ T * ((splitWeylElement l p T * σ : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R)) (.inl a) (.inl b) =
      if a = b then
        if (a : ℕ) < l then (p a : R) else
          ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
            (.inr (.inr a)) (.inl a)
      else 0 := by
  rw [Subgroup.coe_mul, Units.val_mul, coe_splitWeylElement, splitGram_mul_apply_inl,
    splitWeylMatrix_mul_apply_eStar]
  split_ifs with hal hab hab
  · rw [apply_inl_row_of_mem_floorFixingSubgroup hσ hal, hab, Matrix.one_apply_eq, mul_one]
  · rw [apply_inl_row_of_mem_floorFixingSubgroup hσ hal,
      Matrix.one_apply_ne (by simpa using hab), mul_zero]
  · rw [hab]
  · -- `a = l`, so `b < l` and `σ` fixes `e_b`
    have hbl : (b : ℕ) < l := by
      have : (a : ℕ) ≠ b := fun h ↦ hab (Fin.ext h)
      omega
    rw [(mem_floorFixingSubgroup ϱ T).1 hσ _ _ (by simpa using hbl),
      Matrix.one_apply_ne (by simp)]

/-- *The leading minors of $`u^{-1} w_p \sigma u'`.* For $`u, u' \in U`, $`\sigma \in H_l` and
$`j \le \min(l + 1, \varrho)`, the leading minor $`\delta_j(u^{-1} w_p \sigma u')` is the product of
the $`p_a` for $`a < \min(j, l)`, times the pivot $`\sigma_{e^*_l, e_l}` when $`j = l + 1`. -/
theorem frameMinor_inv_mul_splitWeylElement_mul_mul {l : ℕ} (p : Fin ϱ → Rˣ)
    {u u' σ : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T)
    (hσ : σ ∈ floorFixingSubgroup ϱ T l) (j : Fin (ϱ + 2)) (hjϱ : (j : ℕ) ≤ ϱ)
    (hj : (j : ℕ) ≤ l + 1) :
    frameMinor T (((u⁻¹ * splitWeylElement l p T * σ * u' : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) j =
      ∏ a : Fin j, if (a : ℕ) < l then (p (Fin.castLE hjϱ a) : R) else
        ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
          (.inr (.inr (Fin.castLE hjϱ a))) (.inl (Fin.castLE hjϱ a)) := by
  have h_coe : (((u⁻¹ * splitWeylElement l p T * σ * u' : unitaryGroupOf (splitGram ϱ T)) :
      GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      (((u⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *
      (((splitWeylElement l p T * σ : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *
      ((u' : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
  -- The first `j` frame vectors are `e_a`, and the block of `J w_p σ` on them is diagonal.
  rw [h_coe, frameMinor_inv_mul_mul_of_mem_besselU hu hu', frameMinor_def, ← det_diagonal]
  congr 1
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  rw [submatrix_apply, frameGram_apply,
    besselFrame_eq_inl (b := Fin.castLE j.is_le a) (by simp; omega),
    besselFrame_eq_inl (b := Fin.castLE j.is_le b) (by simp; omega),
    splitGram_mul_splitWeylElement_mul_apply_inl_inl p hσ (by simp; omega) (by simp; omega),
    diagonal_apply]
  have hcast (c : Fin j) : (⟨(Fin.castLE j.is_le c : ℕ), by simp; omega⟩ : Fin ϱ) =
      Fin.castLE hjϱ c := Fin.ext (by simp)
  rw [hcast a, hcast b]
  simp only [(Fin.castLE_injective hjϱ).eq_iff, Fin.val_castLE]

/-- *The leading minors of a Weyl element.* For $`j \le \varrho` and $`j \le l`, the leading minor
of order {lean}`j` of the frame Gram matrix of the Weyl element $`w_p` of the first {lean}`l` pairs
is $`p_0 \cdots p_{j-1}`. -/
theorem frameMinor_splitWeylElement {l : ℕ} (p : Fin ϱ → Rˣ) (j : Fin (ϱ + 2))
    (hjϱ : (j : ℕ) ≤ ϱ) (hj : (j : ℕ) ≤ l) :
    frameMinor T ((splitWeylElement l p T : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) j =
      ∏ a : Fin j, (p (Fin.castLE hjϱ a) : R) := by
  have h := frameMinor_inv_mul_splitWeylElement_mul_mul (T := T) p (one_mem _) (one_mem _)
    (one_mem (floorFixingSubgroup ϱ T l)) j hjϱ (by omega)
  rw [inv_one, one_mul, mul_one, mul_one] at h
  rw [h]
  exact Finset.prod_congr rfl fun a _ ↦ by
    have ha : (a : ℕ) < l := by omega
    simp [ha]

/-- *A Weyl element commutes with the fixer of its floors.* The Weyl element of the first {lean}`l`
hyperbolic pairs commutes with every element of $`H_l`. -/
theorem commute_splitWeylElement {l : ℕ} (p : Fin ϱ → Rˣ) {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T l) : Commute (splitWeylElement l p T) s := by
  set W : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R := splitWeylMatrix ϱ l p
  set S : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R :=
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  -- At a basis vector `k` of an exchanged pair `a < l` the row and the column of `s` are those of
  -- `1`; at any other `k` the row and the column of `W` are.
  have h_supp (k : BesselIndex ϱ κ) :
      ((∀ i, W i k = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i k) ∧
          ∀ j, W k j = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k j) ∨
        ((∀ i, S i k = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i k) ∧
          ∀ j, S k j = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k j) := by
    rcases k with a | x | a
    · by_cases ha : (a : ℕ) < l
      · exact .inr ⟨fun i ↦ (mem_floorFixingSubgroup ϱ T).1 hs i _ (by simpa using ha),
          apply_inl_row_of_mem_floorFixingSubgroup hs ha⟩
      · exact .inl ⟨splitWeylMatrix_apply_inl_of_not_lt l p ha,
          splitWeylMatrix_inl_apply_of_not_lt l p ha⟩
    · exact .inl ⟨fun i ↦ splitWeylMatrix_apply_middle l p i x, splitWeylMatrix_middle_apply l p x⟩
    · by_cases ha : (a : ℕ) < l
      · exact .inr ⟨fun i ↦ (mem_floorFixingSubgroup ϱ T).1 hs i _ (by simpa using ha),
          apply_eStar_of_mem_floorFixingSubgroup hs ha⟩
      · exact .inl ⟨splitWeylMatrix_apply_eStar_of_not_lt l p ha,
          splitWeylMatrix_eStar_apply_of_not_lt l p ha⟩
  refine Subtype.ext <| Units.ext ?_
  simp only [Subgroup.coe_mul, Units.val_mul, coe_splitWeylElement]
  exact Matrix.mul_comm_of_forall_apply_eq_one_apply h_supp

/-- The column $`e_c` of $`w_p \sigma`, for $`\sigma \in H_l` and $`c < l`, is $`p_c e^*_c`. -/
theorem splitWeylElement_mul_apply_inl {l : ℕ} (p : Fin ϱ → Rˣ)
    {σ : unitaryGroupOf (splitGram ϱ T)} (hσ : σ ∈ floorFixingSubgroup ϱ T l)
    (k : BesselIndex ϱ κ) {c : Fin ϱ} (hc : (c : ℕ) < l) :
    (((splitWeylElement l p T * σ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k (.inl c) =
      if k = .inr (.inr c) then (p c : R) else 0 := by
  have hfix := (mem_floorFixingSubgroup ϱ T).1 hσ
  rw [Subgroup.coe_mul, Units.val_mul, coe_splitWeylElement, Matrix.mul_apply,
    Finset.sum_eq_single (.inl c) (fun m _ hm ↦ by
      rw [hfix _ _ (by simpa using hc), Matrix.one_apply_ne hm, mul_zero]) (by simp),
    hfix _ _ (by simpa using hc), Matrix.one_apply_eq, mul_one]
  rcases k with d | m | d
  · obtain rfl | hdc := eq_or_ne d c
    · simp [hc]
    · simp [hdc]
  · simp
  · obtain rfl | hdc := eq_or_ne d c
    · simp [hc]
    · simp [hdc]

/-- The quotient $`w_p^{-1} w'_p` of the Weyl elements of the first {lean}`a` and $`a + 1` pairs
fixes the basis vectors of floor below {lean}`a`. -/
theorem inv_splitWeylElement_mul_splitWeylElement_succ_mem_floorFixingSubgroup (p : Fin ϱ → Rˣ)
    (a : Fin ϱ) :
    (splitWeylElement a p T)⁻¹ * splitWeylElement (a + 1) p T ∈ floorFixingSubgroup ϱ T a := by
  refine (mem_floorFixingSubgroup ϱ T).2 fun i k hk ↦ ?_
  rw [Subgroup.coe_mul, Units.val_mul, splitWeylElement_inv, coe_splitWeylElement,
    coe_splitWeylElement]
  rcases k with c | (m | ⟨⟩) | c
  · have hc : c < a := Fin.lt_def.2 (by simpa using hk)
    rw [mul_splitWeylMatrix_apply_inl]
    rcases i with d | m | d
    · obtain rfl | hdc := eq_or_ne d c
      · simp [hc, lt_asymm hc]
      · simp [hdc]
    · simp
    · obtain rfl | hdc := eq_or_ne d c
      · simp [hc, hc.le]
      · simp [hdc]
  · simp at hk; omega
  · simp at hk; omega
  · have hc : c < a := Fin.lt_def.2 (by simpa using hk)
    have key : star (p c : R) * star (((p c)⁻¹ : Rˣ) : R) = 1 := by
      simpa using Units.mul_inv (star (p c))
    rw [mul_splitWeylMatrix_apply_eStar]
    rcases i with d | m | d
    · obtain rfl | hdc := eq_or_ne d c
      · simp [hc, hc.le]
      · simp [hdc]
    · simp
    · obtain rfl | hdc := eq_or_ne d c
      · simp [hc.le, key, not_le.2 hc]
      · simp [hdc]

/-- The quotient $`w_p^{-1} w'_p` of the Weyl elements of the first {lean}`a` and $`a + 1` pairs
sends $`e_a` to $`p_a e^*_a`. -/
theorem inv_splitWeylElement_mul_splitWeylElement_succ_mulVec_single_inl (p : Fin ϱ → Rˣ)
    (a : Fin ϱ) :
    ((((splitWeylElement a p T)⁻¹ * splitWeylElement (a + 1) p T :
        unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (.inl a) 1 =
      (p a : R) • Pi.single (.inr (.inr a)) 1 := by
  ext i
  rw [mulVec_single_one, col_apply, Subgroup.coe_mul, Units.val_mul, splitWeylElement_inv,
    coe_splitWeylElement, coe_splitWeylElement, mul_splitWeylMatrix_apply_inl,
    splitWeylMatrix_apply_eStar_of_not_lt _ _ (lt_irrefl _)]
  rcases i with d | m | d <;> simp [Matrix.one_apply, Pi.single_apply]

/-- The Weyl element of the first {lean}`l` pairs depends only on the parameters $`p_a` with
$`a < l`. -/
theorem splitWeylElement_congr {l : ℕ} {p q : Fin ϱ → Rˣ}
    (h : ∀ a : Fin ϱ, (a : ℕ) < l → p a = q a) :
    splitWeylElement l p T = splitWeylElement l q T :=
  Subtype.ext <| Units.ext <| by
    simpa only [coe_splitWeylElement] using splitWeylMatrix_congr l p h

end WeylFloor

/-! ### A minor of $`s w_p` -/

section WeylMinor

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- For $`s \in Q_j` and $`a < j`, the minor of $`s w_p` on the rows $`e^*_0, \ldots, e^*_{a-1}, i`
and the columns $`e_0, \ldots, e_a` is $`p_0 \cdots p_a s_{i, e^*_a}`: the block is lower
triangular, with the $`p_b`, $`b < a`, and $`s_{i, e^*_a} p_a` on the diagonal. -/
theorem det_submatrix_mul_splitWeylElement {j : ℕ} (p : Fin ϱ → Rˣ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ partialUnitriangularSubgroup ϱ T j) {a : Fin ϱ}
    (ha : (a : ℕ) < j) (i : BesselIndex ϱ κ) :
    ((((s * splitWeylElement j p T : unitaryGroupOf (splitGram ϱ T)) :
        GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix
        (fun b : Fin (a + 1) ↦ if b = Fin.last a then i else .inr (.inr (Fin.castLE a.is_lt b)))
        (besselFrame ∘ Fin.castLE (Nat.le_succ_of_le a.is_lt))).det =
      (∏ b : Fin (a + 1), (p (Fin.castLE a.is_lt b) : R)) *
        ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
          (.inr (.inr a)) := by
  set S := ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) with hS
  set M := (((s * splitWeylElement j p T : unitaryGroupOf (splitGram ϱ T)) :
      GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix
    (fun b : Fin (a + 1) ↦ if b = Fin.last a then i else .inr (.inr (Fin.castLE a.is_lt b)))
    (besselFrame ∘ Fin.castLE (Nat.le_succ_of_le a.is_lt)) with hM
  -- Below the last row, the rows `e*_b` of `s` are those of `1` on the columns `e*_d`, `b ≤ d`.
  have h_row (b d : Fin (a + 1)) (hbd : b ≤ d) :
      S (.inr (.inr (Fin.castLE a.is_lt b))) (.inr (.inr (Fin.castLE a.is_lt d))) =
        if b = d then 1 else 0 := by
    have hbd' := Fin.le_def.mp hbd
    rw [hS, apply_eStar_of_mem_partialUnitriangularSubgroup hs (by simp; omega)
      fun e he heq ↦ by
        rw [Sum.inr.injEq, Sum.inr.injEq] at heq
        rw [← heq] at he
        simp at he
        omega]
    by_cases h : b = d
    · subst h
      simp
    · rw [Matrix.one_apply_ne (by simpa using h), ite_eq_right h]
  -- `w_p` sends `e_d` to `p_d e*_d`.
  have h_entry (b d : Fin (a + 1)) : M b d =
      S (if b = Fin.last a then i else .inr (.inr (Fin.castLE a.is_lt b)))
        (.inr (.inr (Fin.castLE a.is_lt d))) * p (Fin.castLE a.is_lt d) := by
    have hd : ((Fin.castLE (Nat.le_succ_of_le a.is_lt) d : Fin (ϱ + 1)) : ℕ) < ϱ := by
      simp; omega
    rw [hM, hS, submatrix_apply, Function.comp_apply, besselFrame_eq_inl hd]
    simp [Fin.castLE, mul_splitWeylMatrix_apply_inl, show (d : ℕ) < j by omega]
  have h_lower : M.BlockTriangular OrderDual.toDual := fun b d hbd ↦ by
    have hbd : b < d := OrderDual.toDual_lt_toDual.mp hbd
    rw [h_entry, ite_eq_right (Fin.ne_last_of_lt hbd), h_row b d hbd.le, ite_eq_right hbd.ne,
      zero_mul]
  have h_diag (b : Fin a) : M b.castSucc b.castSucc = p (Fin.castLE a.is_lt b.castSucc) := by
    rw [h_entry, ite_eq_right (Fin.castSucc_lt_last b).ne, h_row _ _ le_rfl, ite_eq_left rfl,
      one_mul]
  have hc : Fin.castLE a.is_lt (Fin.last a) = a := Fin.ext (by simp)
  have h_last : M (Fin.last a) (Fin.last a) = S i (.inr (.inr a)) * p a := by
    rw [h_entry, ite_eq_left rfl, hc]
  rw [det_of_isLowerTriangular _ h_lower, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, h_last,
    hc]
  simp only [h_diag]
  ring

end WeylMinor

end TauCeti
