/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Normed.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Factorial determinant bounds for norms and logarithms

For a square matrix $`A` of size $`n` whose row $`i` is bounded entrywise by $`b(i)`,
{name}`Matrix.abv_det_le_factorial_prod` bounds $`\operatorname{abv}(\det A)` by
$`n! \cdot \prod_i b(i)` for every absolute value $`\operatorname{abv}`. This file records the forms
of that bound used for interpolation determinants:

* the norm form over a seminormed commutative ring with $`\|1\| = 1`, such as $`\mathbb{C}`; for a
  matrix over a number field after a complex embedding $`\sigma`, apply it to the image of $`A`
  under {name}`RingHom.mapMatrix` $`\sigma` and use {name}`RingHom.map_det`;
* the logarithmic form for a real-valued absolute value and a nonzero determinant.

In the logarithmic form every $`b(i)` is positive: a nonzero determinant has no zero row, so each
row has an entry of positive absolute value.

## Main results

* {forward}`Matrix.norm_det_le_factorial_prod`: $`\|\det A\| \le n! \cdot \prod_i b(i)` when
  $`\|A i j\| \le b i`.
* {forward}`Matrix.norm_det_le_factorial_prod_of_nonempty`: the same for a nonempty index type over
  a seminormed commutative ring with no assumption on $`\|1\|`.
* {forward}`Matrix.norm_det_le_factorial_mul_pow`: $`\|\det A\| \le n! \cdot c^n` when
  $`\|A i j\| \le c`; for a nonempty index type it needs no $`\|1\| = 1`
  ({forward}`Matrix.norm_det_le_factorial_mul_pow_of_nonempty`).
* {forward}`Matrix.norm_adjugate_apply_le`: the entries of the adjugate of a matrix of size $`k + 1`
  with entries of norm at most $`c` have norm at most $`k! \cdot c^k`.
* {forward}`Matrix.log_abv_det_le`:
  $`\log(\operatorname{abv}(\det A)) \le \log n! + \sum_i \log(b(i))` when $`\det A \ne 0`.
* {forward}`Matrix.norm_det_le_prod_sum_norm_of_nonempty`: Hadamard's $`\mathcal{l}^1` row bound
  $`\|\det A\| \le \prod_i \sum_j \|A(i, j)\|` for a nonempty index type, with no assumption on
  $`\|1\|`.
* {forward}`ContinuousLinearMap.det_ne_zero_and_norm_inv_det_le_of_norm_le_mul_norm`: a continuous
  linear endomorphism $`L` of {forward_lean}`Fin n → 𝕜` with $`\|v\| \le \Lambda \cdot \|L(v)\|` is
  invertible, and $`\|(\det L)^{-1}\| \le n! \cdot \Lambda^n`, by the norm form applied to the
  matrix of $`L^{-1}`.

## References

* M. Waldschmidt, _Diophantine approximation on linear algebraic groups_, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, Lemma 2.8, p. 43.
-/

public section

open Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- *Factorial determinant bound for a nonempty index type.* Over a seminormed commutative ring,
with no assumption on $`\|1\|`, if the index type is nonempty and row $`i` of {lean}`A` is bounded
entrywise in norm by $`b(i)`, then $`\|\det A\| \le n! \cdot \prod_i b(i)`, where {lean}`n` is the
size of the matrix. -/
theorem norm_det_le_factorial_prod_of_nonempty {R : Type*} [SeminormedCommRing R] [Nonempty n]
    (A : Matrix n n R) {b : n → ℝ} (hA : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ (Fintype.card n).factorial * ∏ i, b i := by
  -- Each of the `n!` Leibniz terms takes one entry from every row.
  have hterm (σ : Equiv.Perm n) : ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ ∏ i, b i := by
    rw [norm_units_zsmul]
    calc ‖∏ i, A (σ i) i‖ ≤ ∏ i, ‖A (σ i) i‖ :=
          TauCeti.norm_prod_le_prod_norm_of_nonempty univ_nonempty _
      _ ≤ ∏ i, b (σ i) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hA _ _
      _ = ∏ i, b i := Equiv.prod_comp σ b
  rw [det_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun σ _ ↦ hterm σ).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- *Factorial determinant bound, norm form.* Over a seminormed commutative ring with $`\|1\| = 1`,
such as $`\mathbb{C}`, if row $`i` of {lean}`A` is bounded entrywise in norm by $`b(i)`, then
$`\|\det A\| \le n! \cdot \prod_i b(i)`, where {lean}`n` is the size of the matrix. The norm need
only be submultiplicative. -/
theorem norm_det_le_factorial_prod {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    (A : Matrix n n R) {b : n → ℝ} (hA : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ (Fintype.card n).factorial * ∏ i, b i := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  exact norm_det_le_factorial_prod_of_nonempty A hA

/-- *Factorial determinant bound for a nonempty index type and a constant bound.* Over a seminormed
commutative ring, with no assumption on $`\|1\|`, if the index type is nonempty and every entry of
{lean}`A` has norm at most {lean}`c`, then $`\|\det A\| \le n! \cdot c^n`, where {lean}`n` is the
size of the matrix. -/
theorem norm_det_le_factorial_mul_pow_of_nonempty {R : Type*} [SeminormedCommRing R] [Nonempty n]
    {A : Matrix n n R} {c : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ (Fintype.card n).factorial * c ^ Fintype.card n := by
  simpa [prod_const, card_univ] using norm_det_le_factorial_prod_of_nonempty A (b := fun _ ↦ c) hA

/-- *Factorial determinant bound for a constant bound.* Over a seminormed commutative ring with
$`\|1\| = 1`, if every entry of {lean}`A` has norm at most {lean}`c`, then
$`\|\det A\| \le n! \cdot c^n`, where {lean}`n` is the size of the matrix. -/
theorem norm_det_le_factorial_mul_pow {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    {A : Matrix n n R} {c : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ (Fintype.card n).factorial * c ^ Fintype.card n := by
  simpa [prod_const, card_univ] using norm_det_le_factorial_prod A (b := fun _ ↦ c) hA

/-- *Entrywise bound for the adjugate.* Over a seminormed commutative ring with $`\|1\| = 1`, if
every entry of a matrix {lean}`A` of size $`k + 1` has norm at most {lean}`c`, then every entry of
its adjugate has norm at most $`k! \cdot c^k`. -/
theorem norm_adjugate_apply_le {R : Type*} [SeminormedCommRing R] [NormOneClass R] {k : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) R} {c : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ c)
    (i j : Fin (k + 1)) : ‖A.adjugate i j‖ ≤ k.factorial * c ^ k := by
  have h := norm_det_le_factorial_mul_pow (A := A.submatrix j.succAbove i.succAbove)
    fun _ _ ↦ hA _ _
  rw [adjugate_fin_succ_eq_det_submatrix]
  -- The sign `(-1) ^ (j + i)` is `1` or `-1`.
  rcases neg_one_pow_eq_or R (j + i : ℕ) with hs | hs <;> simpa [hs] using h

/-- *Factorial determinant bound, logarithmic form.* For a real-valued absolute value {lean}`abv`,
if row $`i` of {lean}`A` is bounded entrywise in {lean}`abv` by $`b(i)` and {lean}`A.det ≠ 0`, then
$`\log(\operatorname{abv}(\det A)) \le \log n! + \sum_i \log(b(i))`, where {lean}`n` is the size of
the matrix. Every $`b(i)` is then positive, since a nonzero determinant has no zero row. -/
theorem log_abv_det_le {R : Type*} [CommRing R] (A : Matrix n n R) (abv : AbsoluteValue R ℝ)
    {b : n → ℝ} (hA : ∀ i j, abv (A i j) ≤ b i) (hdet : A.det ≠ 0) :
    Real.log (abv A.det) ≤ Real.log (Fintype.card n).factorial + ∑ i, Real.log (b i) := by
  have hb : ∀ i, 0 < b i := by
    intro i
    by_contra! h
    exact hdet (det_eq_zero_of_row_eq_zero i fun j ↦
      abv.eq_zero.mp (le_antisymm ((hA i j).trans h) (abv.nonneg _)))
  rw [← Real.log_prod fun i _ ↦ (hb i).ne', ← Real.log_mul (by positivity)
    (prod_pos fun i _ ↦ hb i).ne']
  exact Real.log_le_log (abv.pos hdet) (abv_det_le_factorial_prod A abv hA)

/-- *Hadamard's bound, $`\mathcal{l}^1` row form, for a submultiplicative norm.* Over a seminormed
commutative ring, with no assumption on $`\|1\|`, if the index type is nonempty, then the norm of a
determinant is at most the product of the $`\mathcal{l}^1` norms of the rows. For an absolute value
this is {name}`Matrix.abv_det_le_prod_sum_abv`, which needs no nonemptiness. -/
theorem norm_det_le_prod_sum_norm_of_nonempty {R : Type*} [SeminormedCommRing R] [Nonempty n]
    (A : Matrix n n R) : ‖A.det‖ ≤ ∏ i, ∑ j, ‖A i j‖ := by
  rw [← det_transpose, det_apply]
  calc ‖∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, Aᵀ (σ i) i‖
        ≤ ∑ σ : Equiv.Perm n, ∏ i, ‖A i (σ i)‖ :=
        (norm_sum_le _ _).trans <| sum_le_sum fun σ _ ↦ by
          simpa only [norm_units_zsmul, transpose_apply] using
            TauCeti.norm_prod_le_prod_norm_of_nonempty univ_nonempty fun i ↦ Aᵀ (σ i) i
    _ ≤ ∑ f : n → n, ∏ i, ‖A i (f i)‖ :=
        sum_le_sum_of_injOn (⇑) DFunLike.coe_injective.injOn (subset_univ _)
          (fun _ _ ↦ le_rfl) fun _ _ _ ↦ prod_nonneg fun _ _ ↦ norm_nonneg _
    _ = ∏ i, ∑ j, ‖A i j‖ := (Fintype.prod_sum fun i j ↦ ‖A i j‖).symm

end Matrix

namespace ContinuousLinearMap

/-- *A lower bound makes the determinant invertible, with a factorial bound.* If a continuous linear
endomorphism {lean}`L` of {lean}`Fin n → 𝕜` satisfies {lean}`∀ v, ‖v‖ ≤ Λ * ‖L v‖`, then
$`\det L \ne 0` and $`\|(\det L)^{-1}\| \le n! \cdot \Lambda^n`: the entries of the matrix of
$`L^{-1}` are bounded by {lean}`Λ`. -/
theorem det_ne_zero_and_norm_inv_det_le_of_norm_le_mul_norm {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}
    (L : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) {Λ : ℝ} (hlower : ∀ v, ‖v‖ ≤ Λ * ‖L v‖) :
    LinearMap.det L.toLinearMap ≠ 0 ∧ ‖(LinearMap.det L.toLinearMap)⁻¹‖ ≤ n.factorial * Λ ^ n := by
  -- The lower bound makes `L` injective, hence a linear automorphism `e`.
  have hinj : Function.Injective L.toLinearMap := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.2 fun v (hv : L v = 0) ↦ by simpa [hv] using hlower v)
  let e := LinearEquiv.ofInjectiveEndo L.toLinearMap hinj
  have he (v : Fin n → 𝕜) : ‖e.symm v‖ ≤ Λ * ‖v‖ := by
    simpa [show L (e.symm v) = v from e.apply_symm_apply v] using hlower (e.symm v)
  -- The entries of the matrix of `e⁻¹` are bounded by `Λ`, which bounds `det e⁻¹`.
  have hb (i j : Fin n) : ‖LinearMap.toMatrix' e.symm.toLinearMap i j‖ ≤ Λ := by
    rw [LinearMap.toMatrix'_apply]
    exact (norm_le_pi_norm _ _).trans (by simpa [Pi.norm_single] using he (Pi.single j 1))
  have hdet := Matrix.norm_det_le_factorial_prod _ hb
  rw [LinearMap.det_toMatrix'] at hdet
  -- `det e⁻¹` is the inverse of `det L`, since `e` is `L` as a linear map.
  have hmul : LinearMap.det L.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 :=
    e.det_mul_det_symm
  have hne : LinearMap.det L.toLinearMap ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hsymm : LinearMap.det e.symm.toLinearMap = (LinearMap.det L.toLinearMap)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  exact ⟨hne, by simpa [hsymm] using hdet⟩

end ContinuousLinearMap
