/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A basis of the orthogonal complement of a frame

Let $`A` be a stably finite semiring (for instance a commutative semiring) with a map
$`\sigma : A \to A` (of any type $`S`), and write $`M^{\mathsf{H}} = \sigma(M)^{\mathsf{T}}` (with
$`\sigma` applied entrywise). Let $`J` be a square matrix indexed by $`\nu` and $`g` a square matrix
such that $`G = g^{\mathsf{H}} J g` has a left inverse $`H`. Split the columns of $`g` along an
equivalence $`e : \beta \oplus \alpha \simeq \nu` into a frame $`n = g_{\cdot, \beta}` and the rest,
and put $`k = g H_{\cdot, \alpha}` and $`\lambda = (g^{\mathsf{H}} J)_{\alpha, \cdot}`. Then

* $`\lambda k = 1` ({forward}`Matrix.submatrix_mul_mul_submatrix_eq_one`) and
  $`n^{\mathsf{H}} J k = 0` ({forward}`Matrix.transpose_map_submatrix_mul_mul_eq_zero`);
* every matrix $`F` with $`n^{\mathsf{H}} J F = 0` is $`k (\lambda F)`, and every vector $`u` with
  $`n^{\mathsf{H}} J u = 0` is $`k (\lambda u)` ({forward}`Matrix.eq_mul_of_mul_eq_zero`,
  {forward}`Matrix.eq_mulVec_of_mulVec_eq_zero`), so the columns of $`k` are a basis of the
  $`J`-orthogonal complement of the columns of $`n`.

Jacobi's identity between the Gram determinants of $`n` and of $`k` is in
{module -checked}`TauCeti.LinearAlgebra.Matrix.Determinant.OrthogonalComplement`.

## Main results

* {forward}`Matrix.submatrix_mul_mul_submatrix_eq_one`,
  {forward}`Matrix.transpose_map_submatrix_mul_mul_eq_zero`: $`\lambda k = 1` and
  $`n^{\mathsf{H}} J k = 0`.
* {forward}`Matrix.eq_mul_of_mul_eq_zero`, {forward}`Matrix.eq_mulVec_of_mulVec_eq_zero`: the
  columns of $`k` span the $`J`-orthogonal complement of $`n`.
-/

public section

namespace Matrix

variable {A : Type*} [Semiring A] [IsStablyFiniteRing A] {S : Type*} [FunLike S A A] {σ : S}
  {ν β α γ : Type*} [Fintype ν] [DecidableEq ν] {J g H : Matrix ν ν A}

/-- $`H \cdot G = 1` for $`G = g^{\mathsf{H}} J g` makes {lean}`g` invertible, with inverse
$`H g^{\mathsf{H}} J`. -/
private theorem mul_mul_eq_one (hH : H * ((g.map σ)ᵀ * J * g) = 1) :
    g * (H * ((g.map σ)ᵀ * J)) = 1 :=
  mul_eq_one_comm.1 (by rw [Matrix.mul_assoc, hH])

/-- With $`G = g^{\mathsf{H}} J g`, $`H \cdot G = 1` and a splitting
$`e : \beta \oplus \alpha \simeq \nu`, the matrix $`\lambda = (g^{\mathsf{H}} J)_{\alpha, \cdot}` is
a left inverse of $`k = g H_{\cdot, \alpha}`. -/
theorem submatrix_mul_mul_submatrix_eq_one [DecidableEq α] (hH : H * ((g.map σ)ᵀ * J * g) = 1)
    (e : β ⊕ α ≃ ν) :
    ((g.map σ)ᵀ * J).submatrix (e ∘ Sum.inr) id * (g * H.submatrix id (e ∘ Sum.inr)) = 1 := by
  -- `k` is the block of columns `e (α)` of `g H`
  rw [show g * H.submatrix id (e ∘ Sum.inr) = (g * H).submatrix id (e ∘ Sum.inr) by
    simpa only [Equiv.coe_refl, submatrix_id_id] using
      submatrix_mul_equiv g H id (Equiv.refl ν) (e ∘ Sum.inr)]
  refine submatrix_mul_submatrix_eq_one (e.injective.comp Sum.inr_injective) ?_
  rw [← Matrix.mul_assoc]
  exact mul_eq_one_comm.1 hH

/-- With $`G = g^{\mathsf{H}} J g` and $`H \cdot G = 1`, let $`n = g_{\cdot, \beta}` and
$`k = g H_{\cdot, \alpha}` for a splitting $`e : \beta \oplus \alpha \simeq \nu`. The columns of
$`k` are {lean}`J`-orthogonal to those of $`n`: $`n^{\mathsf{H}} J k = 0`. -/
theorem transpose_map_submatrix_mul_mul_eq_zero (hH : H * ((g.map σ)ᵀ * J * g) = 1)
    (e : β ⊕ α ≃ ν) :
    ((g.submatrix id (e ∘ Sum.inl)).map σ)ᵀ * J * (g * H.submatrix id (e ∘ Sum.inr)) = 0 := by
  -- `k` is the block of columns `e (α)` of `g H`
  rw [show g * H.submatrix id (e ∘ Sum.inr) = (g * H).submatrix id (e ∘ Sum.inr) by
      simpa only [Equiv.coe_refl, submatrix_id_id] using
        submatrix_mul_equiv g H id (Equiv.refl ν) (e ∘ Sum.inr),
    transpose_map_submatrix_mul_mul_submatrix, ← Matrix.mul_assoc, mul_eq_one_comm.1 hH]
  exact Matrix.ext fun _ _ ↦ one_apply_ne fun h ↦ Sum.inl_ne_inr (e.injective h)

/-- With $`G = g^{\mathsf{H}} J g` and $`H \cdot G = 1`, let $`n = g_{\cdot, \beta}` and
$`k = g H_{\cdot, \alpha}` for a splitting $`e : \beta \oplus \alpha \simeq \nu`. Every vector
{lean}`u` with $`n^{\mathsf{H}} J u = 0` is $`k (\lambda u)` for
$`\lambda = (g^{\mathsf{H}} J)_{\alpha, \cdot}`. -/
theorem eq_mulVec_of_mulVec_eq_zero [Fintype α] (hH : H * ((g.map σ)ᵀ * J * g) = 1)
    (e : β ⊕ α ≃ ν) {u : ν → A}
    (hu : (((g.submatrix id (e ∘ Sum.inl)).map σ)ᵀ * J) *ᵥ u = 0) :
    u = (g * H.submatrix id (e ∘ Sum.inr)) *ᵥ ((((g.map σ)ᵀ * J) *ᵥ u) ∘ e ∘ Sum.inr) := by
  rw [transpose_map_submatrix_mul] at hu
  -- the entries `e (β)` of `gᴴ J u` are those of `nᴴ J u`
  have hx : (((g.map σ)ᵀ * J) *ᵥ u) ∘ e ∘ Sum.inl = 0 := funext fun b ↦ congrFun hu b
  calc u
    _ = g *ᵥ (H *ᵥ (((g.map σ)ᵀ * J) *ᵥ u)) := by
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, mul_mul_eq_one hH, one_mulVec]
    _ = _ := by rw [mulVec_eq_mulVec_comp_of_comp_eq_zero e hx, mulVec_mulVec]

/-- With $`G = g^{\mathsf{H}} J g` and $`H \cdot G = 1`, let $`n = g_{\cdot, \beta}` and
$`k = g H_{\cdot, \alpha}` for a splitting $`e : \beta \oplus \alpha \simeq \nu`. Every matrix
{lean}`F` with $`n^{\mathsf{H}} J F = 0` is $`k (\lambda F)` for
$`\lambda = (g^{\mathsf{H}} J)_{\alpha, \cdot}`: this is {name}`Matrix.eq_mulVec_of_mulVec_eq_zero`
for each column of {lean}`F`. -/
theorem eq_mul_of_mul_eq_zero [Fintype α] {F : Matrix ν γ A} (hH : H * ((g.map σ)ᵀ * J * g) = 1)
    (e : β ⊕ α ≃ ν) (hF : ((g.submatrix id (e ∘ Sum.inl)).map σ)ᵀ * J * F = 0) :
    F = (g * H.submatrix id (e ∘ Sum.inr)) * ((g.map σ)ᵀ * J * F).submatrix (e ∘ Sum.inr) id := by
  refine ext_col fun j ↦ ?_
  have hu : (((g.submatrix id (e ∘ Sum.inl)).map σ)ᵀ * J) *ᵥ F.col j = 0 := by
    rw [← col_mul_eq_mulVec_col, hF, col_zero, Pi.zero_apply]
  rw [col_mul_eq_mulVec_col, col_submatrix_eq_comp, col_mul_eq_mulVec_col]
  exact eq_mulVec_of_mulVec_eq_zero hH e hu

end Matrix
