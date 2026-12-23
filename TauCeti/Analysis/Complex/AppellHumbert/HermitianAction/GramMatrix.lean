/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction
public import TauCeti.Analysis.Matrix.Accretive
import scripts.DocRoles

set_option doc.verso true

/-!
# Gram matrices of a Hermitian action

Let $`h` (a proof of {name}`TauCeti.IsHermitianAction` for $`L`, $`F`, $`B` and $`\beta`) be a
Hermitian action on a complex normed space $`V`, and let
$`b : \operatorname{Basis}(\iota, \mathbb{C}, V)` be a $`\mathbb{C}`-basis of $`V`. For each
$`a : R`, the Gram matrix $`\operatorname{gramMatrix}(F, B, b, a)` has $`(i, j)`-entry
$`B(b(i), F(a)(b(j)))`.

## Main results

* {forward}`TauCeti.IsHermitianAction.gramMatrix`: the matrix $`(B (b i) (F a (b j)))_{i, j}`.
* {forward}`TauCeti.IsHermitianAction.posDef_gramMatrix_one`:
  $`\operatorname{gramMatrix}(F, B, b, 1)` is positive definite.
* {forward}`TauCeti.IsHermitianAction.gramMatrix_conjTranspose`:
  $`\operatorname{gramMatrix}(F, B, b, a)^{\mathsf{H}} = \operatorname{gramMatrix}(F, B, b, \operatorname{star}(a))`.
* {forward}`TauCeti.IsHermitianAction.star_dotProduct_mulVec_gramMatrix`: quadratic form evaluation
  $`\operatorname{star}(x) \cdot (\operatorname{gramMatrix}(F, B, b, a)\, x) = B(v, F(a)(v))`,
  where $`v = \sum_i x_i b(i)` is the vector with coordinates $`x` in the basis $`b`.
* {forward}`TauCeti.IsHermitianAction.gramMatrix_mul`:
  $`\operatorname{gramMatrix}(F, B, b, a_1 a_2) = \operatorname{gramMatrix}(F, B, b, a_1) \cdot M`,
  where $`M` is the matrix of $`F(a_2)` in the basis $`b` ({name}`LinearMap.toMatrix`).
* {forward}`TauCeti.IsHermitianAction.det_gramMatrix_mul`:
  $`\det(\operatorname{gramMatrix}(F, B, b, a_1 \cdot a_2)) = \det(\operatorname{gramMatrix}(F, B, b, a_1)) \cdot \det(F(a_2))`.
* {forward}`TauCeti.IsHermitianAction.conj_det_star_eq_det`:
  $`\operatorname{conj}(\det(F(\operatorname{star}(c)))) = \det(F(c))`.
* {forward}`TauCeti.IsHermitianAction.conj_det_gramMatrix_of_star_eq_neg`: for skew-adjoint $`a`,
  $`\operatorname{conj}(\det(\operatorname{gramMatrix}(F, B, b, a))) = (-1)^{\operatorname{card}(\iota)} \det(\operatorname{gramMatrix}(F, B, b, a))`.
* {forward}`TauCeti.IsHermitianAction.conj_det_gramMatrix_pow_of_star_eq_neg`: for skew-adjoint $`a`
  and even $`n`, $`\det(\operatorname{gramMatrix}(F, B, b, a))^n` is fixed by complex conjugation.
* {forward}`TauCeti.IsHermitianAction.det_neg_gramMatrix_mul`: determinant factorization of
  $`-\operatorname{gramMatrix}(F, B, b, a \cdot c)` in terms of
  $`\operatorname{conj}(\det(F(\operatorname{star}(c))))`.
* {forward}`TauCeti.IsHermitianAction.posDef_gramMatrix_star_mul`:
  $`\operatorname{gramMatrix}(F, B, b, \operatorname{star}(a) \cdot a)` is positive definite
  whenever $`F(a)` is injective.
* {forward}`TauCeti.IsHermitianAction.isStrictlyAccretive_neg_gramMatrix_sub_star_mul`:
  $`-\operatorname{gramMatrix}(F, B, b, (c - \operatorname{star}(c)) \cdot c)` is strictly accretive
  whenever $`c` commutes with $`\operatorname{star}(c)` and $`F(c - \operatorname{star}(c))` is
  injective.

## Provenance

Adapted from the Gram-matrix linear-algebra lemmas in
[grh/src/Lib/Shimura/GoodReduction/GaussSums.lean][GaussSums] in grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from a commutative domain and {name}`Module.finBasis` to an arbitrary
{name}`StarRing` $`R` and any finite $`\mathbb{C}`-basis
$`b : \operatorname{Basis}(\iota, \mathbb{C}, V)`.

[GaussSums]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/GoodReduction/GaussSums.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Complex Matrix Module
open scoped ComplexConjugate ComplexOrder

namespace TauCeti.IsHermitianAction

section Basic

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Ring R]

/-- The Gram matrix $`(B (b i) (F a (b j)))_{i, j}` associated to {lean}`F`, {lean}`B`, a
$`\mathbb{C}`-basis {lean}`b`, and an element $`a : R`. -/
noncomputable def gramMatrix {ι : Type*} (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ)
    (b : Basis ι ℂ V) (a : R) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ B (b i) (F a (b j))

/-- Entry formula for {name}`IsHermitianAction.gramMatrix`. -/
@[simp]
theorem gramMatrix_apply {ι : Type*} (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ)
    (b : Basis ι ℂ V) (a : R) (i j : ι) :
    gramMatrix F B b a i j = B (b i) (F a (b j)) :=
  (rfl)

/-- {lean}`gramMatrix F B b` sends $`0` to the zero matrix. -/
@[simp]
theorem gramMatrix_zero {ι : Type*} (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ)
    (b : Basis ι ℂ V) : gramMatrix F B b 0 = 0 := by
  ext i j; simp [gramMatrix_apply]

/-- {lean}`gramMatrix F B b` is additive in the ring element. -/
@[simp]
theorem gramMatrix_add {ι : Type*} (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ)
    (b : Basis ι ℂ V) (a₁ a₂ : R) :
    gramMatrix F B b (a₁ + a₂) = gramMatrix F B b a₁ + gramMatrix F B b a₂ := by
  ext i j; simp [gramMatrix_apply]

/-- {lean}`gramMatrix F B b` commutes with subtraction of ring elements. -/
@[simp]
theorem gramMatrix_sub {ι : Type*} (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ)
    (b : Basis ι ℂ V) (a₁ a₂ : R) :
    gramMatrix F B b (a₁ - a₂) = gramMatrix F B b a₁ - gramMatrix F B b a₂ := by
  ext i j; simp [gramMatrix_apply]

/-- Negating the ring element negates {lean}`gramMatrix F B b`. -/
@[simp]
theorem gramMatrix_neg {ι : Type*} (F : R →+* (V →L[ℂ] V)) (B : V →L[ℝ] V →L[ℂ] ℂ)
    (b : Basis ι ℂ V) (a : R) : gramMatrix F B b (-a) = -gramMatrix F B b a := by
  ext i j; simp [gramMatrix_apply]

/-- Right multiplication on {lean}`gramMatrix F B b` factors through the matrix of {lean}`F a₂` in
{lean}`b`. -/
theorem gramMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (F : R →+* (V →L[ℂ] V))
    (B : V →L[ℝ] V →L[ℂ] ℂ) (b : Basis ι ℂ V) (a₁ a₂ : R) :
    gramMatrix F B b (a₁ * a₂) =
      gramMatrix F B b a₁ * LinearMap.toMatrix b b (F a₂ : V →ₗ[ℂ] V) := by
  ext i j
  simp only [gramMatrix_apply, Matrix.mul_apply, map_mul, mul_apply_eq_comp]
  conv_lhs => rw [← b.sum_repr (F a₂ (b j)), map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [LinearMap.toMatrix_apply, map_smul, smul_eq_mul, mul_comm]

/-- Determinant factorization of {lean}`gramMatrix F B b (a₁ * a₂)`. -/
theorem det_gramMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (F : R →+* (V →L[ℂ] V))
    (B : V →L[ℝ] V →L[ℂ] ℂ) (b : Basis ι ℂ V) (a₁ a₂ : R) :
    (gramMatrix F B b (a₁ * a₂)).det =
      (gramMatrix F B b a₁).det * LinearMap.det (F a₂ : V →ₗ[ℂ] V) := by
  have : FiniteDimensional ℂ V := Module.Finite.of_basis b
  rw [gramMatrix_mul, Matrix.det_mul, LinearMap.det_toMatrix]

end Basic

section Hermitian

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  [Ring R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

/-- Taking the conjugate transpose of {lean}`gramMatrix F B b a` applies {name}`star` to {lean}`a`.
-/
theorem gramMatrix_conjTranspose {ι : Type*} (b : Basis ι ℂ V) (a : R) :
    (gramMatrix F B b a)ᴴ = gramMatrix F B b (star a) := by
  ext i j
  rw [Matrix.conjTranspose_apply, gramMatrix_apply, gramMatrix_apply, RCLike.star_def,
    h.conj_apply, h.apply_map]

/-- Evaluation of the quadratic form {lean}`star x ⬝ᵥ gramMatrix F B b a *ᵥ x`. -/
theorem star_dotProduct_mulVec_gramMatrix {ι : Type*} [Fintype ι] (b : Basis ι ℂ V) (a : R)
    (x : ι → ℂ) :
    star x ⬝ᵥ gramMatrix F B b a *ᵥ x = B (b.equivFun.symm x) (F a (b.equivFun.symm x)) := by
  rw [Basis.equivFun_symm_apply, map_sum, map_sum]
  simp only [sum_apply, dotProduct, mulVec, gramMatrix_apply, Pi.star_apply, RCLike.star_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [h.apply_smul_left, mul_comm]

/-- For self-adjoint {lean}`a`, {lean}`gramMatrix F B b a` is Hermitian. -/
theorem isHermitian_gramMatrix {ι : Type*} (b : Basis ι ℂ V) {a : R} (ha : IsSelfAdjoint a) :
    (gramMatrix F B b a).IsHermitian := by
  rw [Matrix.IsHermitian, h.gramMatrix_conjTranspose, ha.star_eq]

/-- If {lean}`F a` is injective, then {lean}`gramMatrix F B b (star a * a)` is positive definite. -/
theorem posDef_gramMatrix_star_mul {ι : Type*} (b : Basis ι ℂ V) {a : R}
    (ha : Function.Injective (F a)) :
    (gramMatrix F B b (star a * a)).PosDef := by
  refine ⟨h.isHermitian_gramMatrix b (IsSelfAdjoint.star_mul_self a), fun x hx ↦ ?_⟩
  have hv : F a (b.repr.symm x) ≠ 0 := fun h0 ↦
    hx (b.repr.symm.injective (ha (by simpa using h0)))
  -- The quadratic form at finitely supported coordinates `x` is `B (F a v) (F a v)` for
  -- `v = b.repr.symm x`.
  convert h.apply_self_pos hv using 1
  rw [h.apply_map, ← mul_apply_eq_comp, ← map_mul, Basis.repr_symm_apply,
    Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, map_sum, map_smul, sum_apply, h.apply_smul_left]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum, mul_comm, mul_left_comm]

/-- The Gram matrix {lean}`gramMatrix F B b 1` of {lean}`B` itself is positive definite. -/
theorem posDef_gramMatrix_one {ι : Type*} (b : Basis ι ℂ V) :
    (gramMatrix F B b 1).PosDef := by
  simpa using h.posDef_gramMatrix_star_mul b (a := 1) (by simpa using Function.injective_id)

/-- For a Hermitian action, $`\operatorname{conj}(\det(F(\operatorname{star}(c)))) = \det(F(c))`. -/
theorem conj_det_star_eq_det (c : R) :
    conj (LinearMap.det (F (star c) : V →ₗ[ℂ] V)) = LinearMap.det (F c : V →ₗ[ℂ] V) := by
  by_cases hfin : Module.Finite ℂ V
  swap
  · simp [LinearMap.det_eq_one_of_not_module_finite hfin]
  let b : Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.finBasis ℂ V
  -- Write `gramMatrix F B b a = G₁ * toMatrix (F a)` with `G₁ = gramMatrix F B b 1`.
  have hG (a : R) : gramMatrix F B b a =
      gramMatrix F B b 1 * LinearMap.toMatrix b b (F a : V →ₗ[ℂ] V) := by
    simpa only [one_mul] using gramMatrix_mul F B b 1 a
  have hconj1 : conj (gramMatrix F B b 1).det = (gramMatrix F B b 1).det := by
    rw [← RCLike.star_def, ← Matrix.det_conjTranspose,
      h.isHermitian_gramMatrix b (IsSelfAdjoint.one R)]
  -- Take determinants of `(gramMatrix F B b (star c))ᴴ = gramMatrix F B b c` and cancel the
  -- nonzero factor `det (gramMatrix F B b 1)`.
  have hdet := congrArg Matrix.det (h.gramMatrix_conjTranspose b (star c))
  rw [star_star, hG (star c), hG c] at hdet
  simpa [Matrix.det_mul, hconj1, mul_comm, (h.posDef_gramMatrix_one b).det_pos.ne'] using hdet

/-- For skew-adjoint {lean}`a` ({lean}`star a = -a`), conjugation scales
{lean}`det (gramMatrix F B b a)` by {lean}`(-1) ^ Fintype.card ι`. -/
theorem conj_det_gramMatrix_of_star_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ V) {a : R} (ha : star a = -a) :
    conj (gramMatrix F B b a).det = (-1 : ℂ) ^ Fintype.card ι * (gramMatrix F B b a).det := by
  rw [← RCLike.star_def, ← Matrix.det_conjTranspose, h.gramMatrix_conjTranspose, ha,
    gramMatrix_neg, Matrix.det_neg]

/-- For skew-adjoint {lean}`a` ({lean}`star a = -a`) and even {lean}`n`, the {lean}`n`-th power of
{lean}`det (gramMatrix F B b a)` is fixed by complex conjugation. -/
theorem conj_det_gramMatrix_pow_of_star_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ V) {a : R} (ha : star a = -a) {n : ℕ} (hn : Even n) :
    conj (gramMatrix F B b a).det ^ n = (gramMatrix F B b a).det ^ n := by
  rw [h.conj_det_gramMatrix_of_star_eq_neg b ha, mul_pow, ← pow_mul,
    (hn.mul_left _).neg_one_pow, one_mul]

/-- Determinant factorization of {lean}`-gramMatrix F B b (a * c)` in terms of {lean}`F (star c)`.
-/
theorem det_neg_gramMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ V) (a c : R) :
    (-gramMatrix F B b (a * c)).det =
      (-1 : ℂ) ^ Fintype.card ι * (gramMatrix F B b a).det *
        conj (LinearMap.det (F (star c) : V →ₗ[ℂ] V)) := by
  rw [Matrix.det_neg, det_gramMatrix_mul, h.conj_det_star_eq_det, mul_assoc]

/-- Whenever {lean}`c` commutes with {lean}`star c` and {lean}`F (c - star c)` is injective, the
matrix {lean}`-gramMatrix F B b ((c - star c) * c)` is strictly accretive. -/
theorem isStrictlyAccretive_neg_gramMatrix_sub_star_mul {ι : Type*}
    (b : Basis ι ℂ V) (c : R) (hcomm : Commute c (star c))
    (hκ : Function.Injective (F (c - star c))) :
    (-gramMatrix F B b ((c - star c) * c)).IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff_posDef]
  have hadd : -gramMatrix F B b ((c - star c) * c) +
      (-gramMatrix F B b ((c - star c) * c))ᴴ =
      gramMatrix F B b (star (c - star c) * (c - star c)) := by
    rw [Matrix.conjTranspose_neg, h.gramMatrix_conjTranspose, ← gramMatrix_neg, ← gramMatrix_neg,
      ← gramMatrix_add]
    congr 1
    simp only [star_mul, star_sub, star_star, mul_sub, sub_mul, hcomm.eq]
    abel
  rw [hadd]
  exact h.posDef_gramMatrix_star_mul b hκ

end Hermitian

end TauCeti.IsHermitianAction
