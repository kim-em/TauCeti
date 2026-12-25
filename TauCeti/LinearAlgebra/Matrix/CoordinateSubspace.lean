/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Triangular
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrices preserving a coordinate subspace

Let $`p` be a decidable predicate on the indices $`n` of $`R^n` and
$`K = (1 : \operatorname{Matrix}(n, n, R)).\operatorname{submatrix}(\operatorname{id}, \operatorname{val})`
the inclusion of the coordinates $`\{i \mid p(i)\}`. A square matrix $`M` maps the span of these
coordinates to itself when its entries $`(i, l)` with $`\neg p i` and $`p(l)` vanish, and then
$`M K = K M_+`, where $`M_+` is the block of $`M` on $`\{i \mid p(i)\}`. A matrix whose rows outside
$`p` vanish is $`K` times its rows in $`p`. These identities are read through an invertible change
of coordinates $`x`, as used for adelic frames: if $`x G x^{-1}` preserves the coordinate subspace,
then $`G` acts on the frame $`x^{-1} K` by the block $`(x G x^{-1})_+`.

For integer weights $`wt : n \to \mathbb{Z}` and the coordinates of positive weight: if $`A` agrees
with $`C` in the columns of positive weight and $`C` is the identity at the entries $`(i, l)` with
$`wt i \le \min 0 (wt l)`, then $`A` preserves the coordinates of positive weight and its block
there has determinant $`\det C`.

## Main results

* {forward}`Matrix.submatrix_one_subtype_mul_apply`: the entries of $`K B`.
* {forward}`Matrix.mul_submatrix_one_subtype`: $`M K = K M_+` when $`M` preserves the coordinate
  subspace.
* {forward}`Matrix.submatrix_one_subtype_mul_submatrix`: a matrix whose rows outside $`p` vanish is
  $`K` times its rows in $`p`.
* {forward}`Matrix.mul_inv_mul_submatrix_one_subtype`,
  {forward}`Matrix.mul_inv_mul_mul_eq_mul_add_submatrix_one_subtype_mul`: the same identities
  through a change of coordinates $`x`.
* {forward}`Matrix.apply_eq_zero_of_posWeight_of_eq_one_of_wt_le_min`,
  {forward}`Matrix.det_submatrix_posWeight_of_eq_one_of_wt_le_min`: the weight criterion above.

## References

Ported from the source's lemma on adelic multiplication of submatrices, the source's lemma on the
action on frames of the rational coordinate submatrix and the private the source's determinant lemma
for submatrices of large degree in [src/Lib/Weil/Periods/ConstantTerm.lean][ConstantTerm] of the
community Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis,
commit [bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). There the identities are stated for the adelic frames of a
space and the coordinates of positive weight; here they hold over any ring and for any coordinate
subspace.

[ConstantTerm]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Periods/ConstantTerm.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

namespace Matrix

variable {n n₀ m R : Type*} [Fintype n] [DecidableEq n] {p : n → Prop} [DecidablePred p]

section Semiring

variable [NonAssocSemiring R]

/-- The entry $`(i, j)` of $`K B`, for the inclusion $`K` of the coordinates {lean}`{i // p i}`, is
the entry $`(i, j)` of {lean}`B` if {lean}`p i` and $`0` otherwise. -/
theorem submatrix_one_subtype_mul_apply {B : Matrix {i // p i} m R} (i : n) (j : m) :
    ((1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) * B) i j =
      if h : p i then B ⟨i, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  simp only [submatrix_apply, id_eq, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun k _ hk ↦ ite_eq_right fun h ↦ hk (Subtype.ext h.symm))
      (by simp)]
    simp
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h : i = k.val ↦ hi (h ▸ k.property)

/-- If {lean}`M` preserves the coordinates {lean}`{i // p i}`, that is
{lean}`∀ i l, ¬p i → p l → M i l = 0` whenever $`\neg p i` and $`p(l)`, then $`M K = K M_+` for the
inclusion $`K` of these coordinates and the block $`M_+` of {lean}`M` on them. -/
theorem mul_submatrix_one_subtype {M : Matrix n n R}
    (hM : ∀ i l, ¬p i → p l → M i l = 0) :
    M * (1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) =
      (1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) *
        M.submatrix Subtype.val Subtype.val := by
  ext i l
  -- `M K` is the submatrix of `M` on the columns in `p`, by Mathlib's `mul_submatrix_one`.
  refine (congrFun (congrFun (mul_submatrix_one (Equiv.refl n) Subtype.val M) i) l).trans ?_
  rw [submatrix_one_subtype_mul_apply]
  split_ifs with hi
  · -- The value of `⟨i, hi⟩ : {i // p i}` is `i`.
    rfl
  · exact hM i l hi l.property

/-- A matrix {lean}`B` whose rows outside {lean}`p` vanish is $`K B_+`, for the inclusion $`K` of
the coordinates {lean}`{i // p i}` and the rows $`B_+` of {lean}`B` in {lean}`p`. -/
theorem submatrix_one_subtype_mul_submatrix {B : Matrix n m R} (hB : ∀ i j, ¬p i → B i j = 0) :
    (1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) *
        B.submatrix Subtype.val id = B := by
  ext i j
  rw [submatrix_one_subtype_mul_apply]
  split_ifs with hi
  · rw [submatrix_apply, id_eq]
  · exact (hB i j hi).symm

end Semiring

section CommRing

variable [CommRing R]

/-- If $`x G x^{-1}` preserves the coordinates {lean}`{i // p i}`, then {lean}`G` acts on the frame
$`x^{-1} K` by the block $`(x G x^{-1})_+`: $`G (x^{-1} K) = (x^{-1} K) (x G x^{-1})_+`. -/
theorem mul_inv_mul_submatrix_one_subtype (x : GL n R) (G : Matrix n n R)
    (h : ∀ i l, ¬p i → p l → ((x : Matrix n n R) * G * (x : Matrix n n R)⁻¹) i l = 0) :
    G * ((x : Matrix n n R)⁻¹ * (1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n)) =
      (x : Matrix n n R)⁻¹ * (1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) *
        ((x : Matrix n n R) * G * (x : Matrix n n R)⁻¹).submatrix Subtype.val Subtype.val := by
  rw [Matrix.mul_assoc (x : Matrix n n R)⁻¹, ← mul_submatrix_one_subtype h]
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnits_det_units x), Matrix.one_mul]

/-- If the rows outside {lean}`p` of $`\Delta = (x G x^{-1}) \iota - \iota (x_0 G_0 x_0^{-1})`
vanish, then {lean}`G` moves the frame $`x^{-1} \iota x_0` to $`(x^{-1} \iota x_0) G_0` up to the
frame $`x^{-1} K`: $`G (x^{-1} \iota x_0) = (x^{-1} \iota x_0) G_0 + (x^{-1} K) (\Delta_+ x_0)`,
with $`\Delta_+` the rows of $`\Delta` in {lean}`p`. -/
theorem mul_inv_mul_mul_eq_mul_add_submatrix_one_subtype_mul [Fintype n₀] [DecidableEq n₀]
    (x : GL n R) (x₀ : GL n₀ R) (G : Matrix n n R) (G₀ : Matrix n₀ n₀ R) (ι : Matrix n n₀ R)
    (h : ∀ i j, ¬p i → ((x : Matrix n n R) * G * (x : Matrix n n R)⁻¹ * ι -
      ι * ((x₀ : Matrix n₀ n₀ R) * G₀ * (x₀ : Matrix n₀ n₀ R)⁻¹)) i j = 0) :
    G * ((x : Matrix n n R)⁻¹ * (ι * (x₀ : Matrix n₀ n₀ R))) =
      (x : Matrix n n R)⁻¹ * (ι * (x₀ : Matrix n₀ n₀ R)) * G₀ +
        (x : Matrix n n R)⁻¹ * (1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) *
          (((x : Matrix n n R) * G * (x : Matrix n n R)⁻¹ * ι -
            ι * ((x₀ : Matrix n₀ n₀ R) * G₀ * (x₀ : Matrix n₀ n₀ R)⁻¹)).submatrix
              Subtype.val id * (x₀ : Matrix n₀ n₀ R)) := by
  rw [Matrix.mul_assoc (x : Matrix n n R)⁻¹
      ((1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n)),
    ← Matrix.mul_assoc ((1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n)),
    submatrix_one_subtype_mul_submatrix h]
  -- Expand `Δ`; the terms of `ι G₀` cancel and `x⁻¹ (x G x⁻¹) ι x₀ = G x⁻¹ ι x₀`.
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnits_det_units x₀), Matrix.mul_one]
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnits_det_units x), Matrix.one_mul]
  abel

end CommRing

variable {wt : n → ℤ}

omit [Fintype n] in
/-- If {lean}`A` agrees with {lean}`C` in the columns of positive weight and {lean}`C` is the
identity at the entries $`(i, l)` with {lean}`wt i ≤ min 0 (wt l)`, then {lean}`A` preserves the
coordinates of positive weight: {lean}`A i l = 0` whenever $`wt i \le 0 < wt l`. -/
theorem apply_eq_zero_of_posWeight_of_eq_one_of_wt_le_min [Zero R] [One R] {A C : Matrix n n R}
    (hAC : ∀ i l, 0 < wt l → A i l = C i l)
    (hC : ∀ i l, wt i ≤ 0 → wt i ≤ wt l → C i l = (1 : Matrix n n R) i l) {i l : n}
    (hi : wt i ≤ 0) (hl : 0 < wt l) : A i l = 0 := by
  rw [hAC i l hl, hC i l hi (by omega), one_apply_ne (ne_of_apply_ne wt (by omega))]

/-- If {lean}`A` agrees with {lean}`C` in the columns of positive weight and {lean}`C` is the
identity at the entries $`(i, l)` with $`wt i \le \min 0 (wt l)`, then the block of {lean}`A` in
positive weights has determinant {lean}`det C`. -/
theorem det_submatrix_posWeight_of_eq_one_of_wt_le_min [CommRing R] {A C : Matrix n n R}
    (hAC : ∀ i l, 0 < wt l → A i l = C i l)
    (hC : ∀ i l, wt i ≤ 0 → wt i ≤ wt l → C i l = (1 : Matrix n n R) i l) :
    (A.submatrix (Subtype.val : {i // 0 < wt i} → n) Subtype.val).det = C.det := by
  -- `C` is block triangular, with a unitriangular block in weights `≤ 0`.
  have h_low : (C.toBlock (¬0 < wt ·) (¬0 < wt ·)).det = 1 :=
    det_eq_one_of_apply_eq_ite_of_le (fun i ↦ wt i.val) fun a b hab ↦ by
      rw [toBlock_apply, hC a b (not_lt.1 a.property) hab, Matrix.one_apply]
      simp [Subtype.ext_iff]
  calc (A.submatrix (Subtype.val : {i // 0 < wt i} → n) Subtype.val).det
      = (C.toBlock (0 < wt ·) (0 < wt ·)).det :=
        congrArg det (Matrix.ext fun i l ↦ hAC i l l.property)
    _ = C.det := by
        rw [twoBlockTriangular_det C (0 < wt ·) fun i hi l hl ↦
          (hAC i l hl).symm.trans (apply_eq_zero_of_posWeight_of_eq_one_of_wt_le_min hAC hC
            (not_lt.1 hi) hl), h_low, mul_one]

end Matrix
