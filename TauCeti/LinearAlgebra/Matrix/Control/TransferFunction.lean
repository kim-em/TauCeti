/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Transfer functions and tangential interpolation by projection

For a descriptor system $`E x' = A x + B u`, $`y = C x` with matrices over a commutative ring, the
_transfer function_ is $`H(s) = C (s E - A)^{-1} B`. A Petrov–Galerkin projection with a trial
matrix $`V` and a test matrix $`W` replaces the system by $`(W^T E V, W^T A V, W^T B, C V)`; its
transfer function $`H_r` is the _reduced transfer function_. The transpose $`W^T` is used, not the
conjugate transpose.

Assume that the full pencil $`s E - A` is invertible. Then the reduced transfer function
interpolates the full one along tangent directions: if $`(s E - A)^{-1} B b` lies in the range of
$`V`, then $`H(s) b = H_r(s) b`, for every $`W` for which the reduced pencil is invertible; and if
$`l^T C (s E - A)^{-1}` lies in the range of $`W`, then $`l^T H(s) = l^T H_r(s)`, for every such
$`V`.

## Main definitions

* {forward}`Matrix.transferFunction` applied to $`E, A, B, C, s`: the matrix
  $`C \cdot (s \cdot E - A)^{-1} \cdot B`.
* {forward}`Matrix.reducedTransfer` applied to $`V, W, E, A, B, C, s`: the transfer function of
  $`(W^T \cdot E \cdot V, W^T \cdot A \cdot V, W^T \cdot B, C \cdot V)`.

## Main results

* {forward}`Matrix.continuousAt_transferFunction`: continuity at each regular point of the pencil.
* {forward}`Matrix.reducedTransfer_eq`: $`H_r(s) = C V (W^T (s E - A) V)^{-1} W^T B`.
* {forward}`Matrix.transferFunction_mulVec_eq_of_mem_range`: right tangential interpolation.
* {forward}`Matrix.vecMul_transferFunction_eq_of_mem_range`: left tangential interpolation.
* {forward}`Matrix.transferFunction_sub_reducedTransfer_eq_dotProduct`: the output error as a dual
  row acting on the residual of any trial state.

## Implementation notes

$`{}^{-1}` is Mathlib's {name}`Matrix.inv`, which is $`0` for a matrix whose determinant is not a
unit; the interpolation theorems assume that the determinants of both pencils $`s E - A` and
$`s W^T E V - W^T A V` are units. The interpolation statements work over a commutative ring.
Continuity uses a topological field, with $`\mathbb{C}` as the main example.

The proof of right tangential interpolation is adapted from B. Braams,
[bjbraams/lean-NASC](https://github.com/bjbraams/lean-NASC)
({url}`https://github.com/bjbraams/lean-NASC`), file
[NASC/ModelReduction/ReducedModels.lean](https://github.com/bjbraams/lean-NASC/blob/main/NASC/ModelReduction/ReducedModels.lean)
(the source's right interpolation lemma for projected transfer functions).

## References

* P. Benner, S. Gugercin, K. Willcox, *A survey of projection-based model reduction methods for
  parametric dynamical systems*, SIAM Review 57 (2015), 483–531: (2.6), p. 492, (2.19), p. 495,
  and Theorem 3.1, (3.2)–(3.3), p. 498.
-/

public section

noncomputable section

namespace Matrix

variable {R : Type*} [CommRing R] {n r m q : Type*}

/-- The transfer function $`H(s) = C (s E - A)^{-1} B` of the descriptor system
$`E x' = A x + B u`, $`y = C x`. -/
def transferFunction [Fintype n] [DecidableEq n] (E A : Matrix n n R) (B : Matrix n m R)
    (C : Matrix q n R) (s : R) : Matrix q m R :=
  C * (s • E - A)⁻¹ * B

theorem transferFunction_def [Fintype n] [DecidableEq n] (E A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix q n R) (s : R) :
    transferFunction E A B C s = C * (s • E - A)⁻¹ * B := (rfl)

/-- The transfer function of a descriptor system over a topological field is continuous
at each point where its pencil is invertible. -/
theorem continuousAt_transferFunction {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [Fintype n] [DecidableEq n] {E A : Matrix n n K}
    (B : Matrix n m K) (C : Matrix q n K) {s : K} (hk : IsUnit (s • E - A).det) :
    ContinuousAt (transferFunction E A B C) s := by
  have hc : Continuous fun z : K => z • E - A := by fun_prop
  have hi := continuousAt_matrix_inv (s • E - A)
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hk.ne_zero)
  have hm : Continuous fun D : Matrix n n K => C * D * B := by fun_prop
  have hinv : ContinuousAt (fun z : K => (z • E - A)⁻¹) s :=
    hi.comp (f := fun z : K => z • E - A) hc.continuousAt
  exact hm.continuousAt.comp hinv

/-- The transfer function of the Petrov–Galerkin projection $`(W^T E V, W^T A V, W^T B, C V)` of a
descriptor system, with trial matrix {lean}`V` and test matrix {lean}`W`. The transpose $`W^T` is
used, not the conjugate transpose. -/
def reducedTransfer [Fintype n] [Fintype r] [DecidableEq r] (V W : Matrix n r R)
    (E A : Matrix n n R) (B : Matrix n m R) (C : Matrix q n R) (s : R) : Matrix q m R :=
  transferFunction (Wᵀ * E * V) (Wᵀ * A * V) (Wᵀ * B) (C * V) s

theorem reducedTransfer_def [Fintype n] [Fintype r] [DecidableEq r] (V W : Matrix n r R)
    (E A : Matrix n n R) (B : Matrix n m R) (C : Matrix q n R) (s : R) :
    reducedTransfer V W E A B C s =
      transferFunction (Wᵀ * E * V) (Wᵀ * A * V) (Wᵀ * B) (C * V) s := (rfl)

/-- The reduced transfer function is $`H_r(s) = C V (W^T (s E - A) V)^{-1} W^T B`. -/
theorem reducedTransfer_eq [Fintype n] [Fintype r] [DecidableEq r] (V W : Matrix n r R)
    (E A : Matrix n n R) (B : Matrix n m R) (C : Matrix q n R) (s : R) :
    reducedTransfer V W E A B C s = C * V * (Wᵀ * (s • E - A) * V)⁻¹ * (Wᵀ * B) := by
  rw [reducedTransfer_def, transferFunction_def, smul_sub_mul_mul]

/-- Projecting with $`V = W = 1` does not change the transfer function. -/
@[simp]
theorem reducedTransfer_one_one [Fintype n] [DecidableEq n] (E A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix q n R) (s : R) :
    reducedTransfer (1 : Matrix n n R) 1 E A B C s = transferFunction E A B C s := by
  simp [reducedTransfer_def]

variable [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

/-- *Right tangential interpolation.* If both pencils $`s E - A` and $`s W^T E V - W^T A V` are
invertible and $`(s E - A)^{-1} B b` lies in the range of {lean}`V`, then $`H(s) b = H_r(s) b`.
There is no other condition on {lean}`W`. -/
theorem transferFunction_mulVec_eq_of_mem_range (V W : Matrix n r R) (E A : Matrix n n R)
    [Fintype m] (B : Matrix n m R) (C : Matrix q n R) {s : R} (hK : IsUnit (s • E - A).det)
    (hKr : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V).det) (b : m → R)
    (hV : (s • E - A)⁻¹ *ᵥ (B *ᵥ b) ∈ LinearMap.range V.mulVecLin) :
    transferFunction E A B C s *ᵥ b = reducedTransfer V W E A B C s *ᵥ b := by
  obtain ⟨x, hx⟩ := hV
  rw [mulVecLin_apply] at hx
  have hB : B *ᵥ b = (s • E - A) *ᵥ (V *ᵥ x) := by
    rw [hx, mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]
  -- The reduced pencil maps `x` to `Wᵀ B b`.
  have hx' : (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ *ᵥ ((Wᵀ * B) *ᵥ b) = x := by
    have h : (Wᵀ * B) *ᵥ b = (s • (Wᵀ * E * V) - Wᵀ * A * V) *ᵥ x := by
      rw [smul_sub_mul_mul, ← mulVec_mulVec, hB]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [h, mulVec_mulVec, nonsing_inv_mul _ hKr, one_mulVec]
  calc transferFunction E A B C s *ᵥ b
      = C *ᵥ ((s • E - A)⁻¹ *ᵥ (B *ᵥ b)) := by
        simp only [transferFunction_def, mulVec_mulVec, Matrix.mul_assoc]
    _ = C *ᵥ (V *ᵥ ((s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ *ᵥ ((Wᵀ * B) *ᵥ b))) := by rw [hx', hx]
    _ = reducedTransfer V W E A B C s *ᵥ b := by
      simp only [reducedTransfer_def, transferFunction_def, mulVec_mulVec,
        Matrix.mul_assoc]

/-- *Left tangential interpolation.* If both pencils $`s E - A` and $`s W^T E V - W^T A V` are
invertible and $`l^T C (s E - A)^{-1}` lies in the range of {lean}`W`, then
$`l^T H(s) = l^T H_r(s)`. There is no other condition on {lean}`V`. -/
theorem vecMul_transferFunction_eq_of_mem_range (V W : Matrix n r R) (E A : Matrix n n R)
    [Fintype q] (B : Matrix n m R) (C : Matrix q n R) {s : R} (hK : IsUnit (s • E - A).det)
    (hKr : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V).det) (l : q → R)
    (hW : l ᵥ* (C * (s • E - A)⁻¹) ∈ LinearMap.range W.mulVecLin) :
    l ᵥ* transferFunction E A B C s = l ᵥ* reducedTransfer V W E A B C s := by
  obtain ⟨y, hy⟩ := hW
  rw [mulVecLin_apply, ← vecMul_transpose] at hy
  have hC : l ᵥ* C = (y ᵥ* Wᵀ) ᵥ* (s • E - A) := by
    rw [hy, vecMul_vecMul, Matrix.mul_assoc, nonsing_inv_mul _ hK, Matrix.mul_one]
  -- The reduced pencil maps `y` to `lᵀ C V`.
  have hy' : (l ᵥ* (C * V)) ᵥ* (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹ = y := by
    have h : l ᵥ* (C * V) = y ᵥ* (s • (Wᵀ * E * V) - Wᵀ * A * V) := by
      rw [smul_sub_mul_mul, ← vecMul_vecMul, hC]
      simp only [vecMul_vecMul, Matrix.mul_assoc]
    rw [h, vecMul_vecMul, mul_nonsing_inv _ hKr, vecMul_one]
  calc l ᵥ* transferFunction E A B C s
      = (l ᵥ* (C * (s • E - A)⁻¹)) ᵥ* B := by rw [transferFunction_def, vecMul_vecMul]
    _ = ((l ᵥ* (C * V)) ᵥ* (s • (Wᵀ * E * V) - Wᵀ * A * V)⁻¹) ᵥ* (Wᵀ * B) := by
      rw [hy', ← hy, vecMul_vecMul]
    _ = l ᵥ* reducedTransfer V W E A B C s := by
      simp only [reducedTransfer_def, transferFunction_def, vecMul_vecMul, Matrix.mul_assoc]

/-- Suppose the full and reduced pencils are invertible at {lean}`s`. For any directions {lean}`b`
and {lean}`l` and trial coordinates {lean}`v`, the output error $`l^T (H(s) - H_r(s)) b` is the dot
product of the residual $`B b - (s E - A) V v` with the dual error row $`l^T (H_I(s) - {H_r}_I(s))`,
where $`H_I` and $`{H_r}_I` are the full and reduced transfer functions with {lean}`B` replaced by
$`I`. -/
theorem transferFunction_sub_reducedTransfer_eq_dotProduct
    [Fintype m] [Fintype q] (V W : Matrix n r R) (E A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix q n R)
    {s : R} (hK : IsUnit (s • E - A).det)
    (hKr : IsUnit (s • (Wᵀ * E * V) - Wᵀ * A * V).det) (b : m → R) (l : q → R) (v : r → R) :
    l ⬝ᵥ (transferFunction E A B C s *ᵥ b) - l ⬝ᵥ (reducedTransfer V W E A B C s *ᵥ b) =
      (B *ᵥ b - (s • E - A) *ᵥ (V *ᵥ v)) ⬝ᵥ
        (l ᵥ* transferFunction E A 1 C s - l ᵥ* reducedTransfer V W E A 1 C s) := by
  let z := (s • E - A) *ᵥ (V *ᵥ v)
  have hz : (s • E - A)⁻¹ *ᵥ ((1 : Matrix n n R) *ᵥ z) ∈ LinearMap.range V.mulVecLin := by
    refine ⟨v, ?_⟩
    simp only [mulVecLin_apply, one_mulVec, z, nonsing_inv_mulVec_mulVec hK]
  have he := transferFunction_mulVec_eq_of_mem_range V W E A 1 C hK hKr z hz
  rw [dotProduct_comm (B *ᵥ b - z)]
  simp only [dotProduct_sub, sub_dotProduct, ← dotProduct_mulVec, he, sub_self, sub_zero]
  simp only [reducedTransfer_def, transferFunction_def, Matrix.mul_one, ← mulVec_mulVec]

end Matrix
