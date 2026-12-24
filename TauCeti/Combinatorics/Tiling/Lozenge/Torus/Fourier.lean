/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Kasteleyn
public import TauCeti.Analysis.Complex.RootsOfUnity.TwistedRoot
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Ring.TwistedPow
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier diagonalisation of the twisted Kasteleyn matrices

For type weights $`(w_1, w_2, w_3)` (the Lean $`w(0)`, $`w(1)`, $`w(2)`) the twisted Kasteleyn
matrix $`K_{ab}` of the $`n_1 \times n_2` torus commutes with the twisted translations, and the
twisted characters $`\chi_{z_1,z_2}(v) = z_1^{v_1} z_2^{v_2}` with $`z_1^{n_1} = (-1)^a`,
$`z_2^{n_2} = (-1)^b` are its eigenvectors, with eigenvalue $`w_3 + w_2 z_1 + w_1 z_2^{-1}`: the row
of $`W(v)` picks up $`w_3 \chi(v)`, $`\pm w_1 \chi(v - e_2)` and $`\pm w_2 \chi(v + e_1)`, and the
signs at the seams are exactly what the twists $`z_1^{n_1} = (-1)^a`, $`z_2^{n_2} = (-1)^b` require.

The $`n` complex numbers $`z` with $`z^n = (-1)^c` are the twisted roots
$`\operatorname{twistedRoot}(n, c, j) = e^{\pi i c/n} \zeta^j` ({forward}`TauCeti.twistedRoot`),
$`j \in [0, n)`, for the primitive root $`\zeta = e^{2\pi i/n}` ({name}`TauCeti.range_twistedRoot`).
The matrix whose columns are the $`n_1 n_2` characters is the Kronecker product of two transposed
Vandermonde matrices on distinct nodes, hence invertible, so $`\det K_{ab}` is the product of the
eigenvalues.

## Main definitions

* {forward_lean}`TauCeti.twistedTorusCharacter z₁ z₂`: the twisted character
  $`v \mapsto z_1^{v_1} z_2^{v_2}` on {forward_lean}`Fin n₁ × Fin n₂`.

## Main statements

* {forward}`TauCeti.twistedKasteleyn_mulVec_twistedTorusCharacter`: for $`z_1^{n_1} = (-1)^a` and
  $`z_2^{n_2} = (-1)^b`, $`K_{ab} \chi_{z_1,z_2} = (w_3 + w_2 z_1 + w_1 z_2^{-1}) \chi_{z_1,z_2}`.
* {forward}`TauCeti.det_twistedKasteleyn_typeWeight`:
  $`\det K_{ab} = \prod_{j_1, j_2} (w_3 + w_2 z_1(j_1) + w_1 z_2(j_2)^{-1})` over the twisted roots.
* {forward}`TauCeti.sum_twistedTorusCharacter_mul_inv`: the twisted torus characters are orthogonal,
  $`\sum_{z_1, z_2} \chi(u) \chi(v)^{-1} = n_1 n_2 [u = v]`.
* {forward}`TauCeti.inv_twistedKasteleyn_typeWeight_apply`: when no eigenvalue vanishes,
  $`K_{ab}^{-1}(B(v'), W(v)) = (n_1 n_2)^{-1} \sum_{z_1, z_2} \chi(v') \chi(v)^{-1} / (w_3 + w_2 z_1 + w_1 z_2^{-1})`,
  where $`\chi(v') \chi(v)^{-1} = z_1^{v'_1 - v_1} z_2^{v'_2 - v_2}`.

## References

* V. Gorin, _Lectures on random lozenge tilings_, Cambridge Stud. Adv. Math. 193 (2021),
  Claims 4.1 and 4.2.
* R. Kenyon, _Lectures on dimers_, IAS/Park City Math. Ser. 16 (2009), Section 4.3.
-/

public section

open Complex Real Kronecker

namespace TauCeti

variable {n₁ n₂ : ℕ}

/-- The twisted character $`v \mapsto z_1^{v_1} z_2^{v_2}` on the fundamental domain
{lean}`Fin n₁ × Fin n₂`. -/
def twistedTorusCharacter (z₁ z₂ : ℂ) (u : Fin n₁ × Fin n₂) : ℂ :=
  z₁ ^ (u.1 : ℕ) * z₂ ^ (u.2 : ℕ)

theorem twistedTorusCharacter_def (z₁ z₂ : ℂ) (u : Fin n₁ × Fin n₂) :
    twistedTorusCharacter z₁ z₂ u = z₁ ^ (u.1 : ℕ) * z₂ ^ (u.2 : ℕ) :=
  (rfl)

/-- *The twisted torus characters are orthogonal.* For {lean}`u` and {lean}`v` in
{lean}`Fin n₁ × Fin n₂`, the sum over the twisted roots $`z_1^{n_1} = (-1)^a`, $`z_2^{n_2} = (-1)^b`
of $`\chi_{z_1,z_2}(u) \chi_{z_1,z_2}(v)^{-1}` is $`n_1 n_2` if $`u = v` and $`0` otherwise. -/
theorem sum_twistedTorusCharacter_mul_inv (a b : Fin 2) (u v : Fin n₁ × Fin n₂) :
    ∑ j : Fin n₁ × Fin n₂,
        twistedTorusCharacter (twistedRoot n₁ a j.1) (twistedRoot n₂ b j.2) u *
          (twistedTorusCharacter (twistedRoot n₁ a j.1) (twistedRoot n₂ b j.2) v)⁻¹ =
      if u = v then (n₁ : ℂ) * n₂ else 0 := by
  simp only [twistedTorusCharacter_def, mul_inv, Fintype.sum_prod_type]
  simp_rw [show ∀ x₁ x₂ y₁ y₂ : ℂ, x₁ * x₂ * (y₁⁻¹ * y₂⁻¹) = x₁ * y₁⁻¹ * (x₂ * y₂⁻¹) from
    fun _ _ _ _ => by ring, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_twistedRoot_pow_mul_inv_pow, Prod.ext_iff]
  by_cases h₁ : u.1 = v.1 <;> by_cases h₂ : u.2 = v.2 <;> simp [h₁, h₂]

variable [NeZero n₁] [NeZero n₂]

/-- *The twisted characters are eigenvectors of $`K_{ab}`.* For type weights $`w_1, w_2, w_3` (the
Lean {lean}`w 0`, {lean}`w 1`, {lean}`w 2`) and $`z_1^{n_1} = (-1)^a`, $`z_2^{n_2} = (-1)^b`,
$`K_{ab} \chi_{z_1,z_2} = (w_3 + w_2 z_1 + w_1 z_2^{-1}) \chi_{z_1,z_2}`. -/
theorem twistedKasteleyn_mulVec_twistedTorusCharacter (w : Fin 3 → ℝ) {a b : Fin 2} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ^ n₁ = (-1) ^ (a : ℕ)) (hz₂ : z₂ ^ n₂ = (-1) ^ (b : ℕ)) :
    ((twistedKasteleyn n₁ n₂ (fun e => w e.k) a b).map ((↑) : ℝ → ℂ)).mulVec
        (twistedTorusCharacter z₁ z₂) =
      ((w 2 : ℂ) + w 1 * z₁ + w 0 * z₂⁻¹) • twistedTorusCharacter z₁ z₂ := by
  funext u
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, twistedKasteleyn_apply, ofReal_add,
    ofReal_mul, apply_ite ((↑) : ℝ → ℂ), ofReal_zero, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply,
    smul_eq_mul, twistedTorusCharacter_def, ofReal_one, ofReal_pow, ofReal_neg]
  have h₁ := pow_val_add_one_mul_twist hz₁ u.1
  have h₂ := pow_val_sub_one_mul_twist hz₂ u.2
  split_ifs at h₁ h₂ ⊢ <;>
    linear_combination (w 0 : ℂ) * z₁ ^ (u.1 : ℕ) * h₂ + (w 1 : ℂ) * z₂ ^ (u.2 : ℕ) * h₁

omit [NeZero n₁] [NeZero n₂] in
/-- The matrix whose columns are the twisted characters $`\chi_{z_1(j_1), z_2(j_2)}`. -/
private theorem kronecker_vandermonde_apply (a b : Fin 2) (u j : Fin n₁ × Fin n₂) :
    ((Matrix.vandermonde (twistedRoot n₁ a)).transpose ⊗ₖ
        (Matrix.vandermonde (twistedRoot n₂ b)).transpose) u j =
      twistedTorusCharacter (twistedRoot n₁ a j.1) (twistedRoot n₂ b j.2) u := by
  simp [Matrix.vandermonde_apply, twistedTorusCharacter_def]

/-- *$`\det K_{ab}` is the product of the eigenvalues* $`w_3 + w_2 z_1 + w_1 z_2^{-1}` over the
twisted roots $`z_1^{n_1} = (-1)^a`, $`z_2^{n_2} = (-1)^b`, for type weights $`w_1, w_2, w_3` (the
Lean {lean}`w 0`, {lean}`w 1`, {lean}`w 2`). -/
theorem det_twistedKasteleyn_typeWeight (w : Fin 3 → ℝ) (a b : Fin 2) :
    ((twistedKasteleyn n₁ n₂ (fun e => w e.k) a b).det : ℂ) =
      ∏ j : Fin n₁ × Fin n₂,
        ((w 2 : ℂ) + w 1 * twistedRoot n₁ a j.1 + w 0 * (twistedRoot n₂ b j.2)⁻¹) := by
  set K := (twistedKasteleyn n₁ n₂ (fun e => w e.k) a b).map ((↑) : ℝ → ℂ)
  set P := (Matrix.vandermonde (twistedRoot n₁ a)).transpose ⊗ₖ
    (Matrix.vandermonde (twistedRoot n₂ b)).transpose
  set ev : Fin n₁ × Fin n₂ → ℂ := fun j =>
    (w 2 : ℂ) + w 1 * twistedRoot n₁ a j.1 + w 0 * (twistedRoot n₂ b j.2)⁻¹
  have hKP : K * P = P * Matrix.diagonal ev := by
    ext u j
    have := congrFun (twistedKasteleyn_mulVec_twistedTorusCharacter w (twistedRoot_pow a j.1)
      (twistedRoot_pow b j.2)) u
    simp only [Matrix.mulVec, dotProduct, ← kronecker_vandermonde_apply, Pi.smul_apply,
      smul_eq_mul] at this
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    exact this.trans (mul_comm _ _)
  have hP : P.det ≠ 0 := by
    rw [Matrix.det_kronecker, Matrix.det_transpose, Matrix.det_transpose]
    exact mul_ne_zero
      (pow_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.2 (twistedRoot_injective a)))
      (pow_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.2 (twistedRoot_injective b)))
  have hdet := congrArg Matrix.det hKP
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at hdet
  have hK : K.det = ∏ j, ev j := mul_left_cancel₀ hP hdet
  have hcoe : ⇑ofRealHom = ((↑) : ℝ → ℂ) := funext ofRealHom_eq_coe
  rw [← hK, ← ofRealHom_eq_coe, RingHom.map_det, RingHom.mapMatrix_apply, hcoe]

/-- *The inverse of $`K_{ab}` in the Fourier basis.* For type weights $`w_1, w_2, w_3` (the Lean
{lean}`w 0`, {lean}`w 1`, {lean}`w 2`) such that no eigenvalue $`w_3 + w_2 z_1 + w_1 z_2^{-1}`
vanishes on the twisted roots $`z_1^{n_1} = (-1)^a`, $`z_2^{n_2} = (-1)^b`,
$`K_{ab}^{-1}(B(v'), W(v)) = (n_1 n_2)^{-1} \sum_{z_1, z_2} \chi_{z_1,z_2}(v') \chi_{z_1,z_2}(v)^{-1} / (w_3 + w_2 z_1 + w_1 z_2^{-1})`,
with $`\chi_{z_1,z_2}(v') \chi_{z_1,z_2}(v)^{-1} = z_1^{v'_1 - v_1} z_2^{v'_2 - v_2}`. -/
theorem inv_twistedKasteleyn_typeWeight_apply (w : Fin 3 → ℝ) (a b : Fin 2)
    (hev : ∀ j : Fin n₁ × Fin n₂,
      (w 2 : ℂ) + w 1 * twistedRoot n₁ a j.1 + w 0 * (twistedRoot n₂ b j.2)⁻¹ ≠ 0)
    (v' v : Fin n₁ × Fin n₂) :
    ((twistedKasteleyn n₁ n₂ (fun e => w e.k) a b).map ((↑) : ℝ → ℂ))⁻¹ v' v =
      ((n₁ : ℂ) * n₂)⁻¹ * ∑ j : Fin n₁ × Fin n₂,
        twistedTorusCharacter (twistedRoot n₁ a j.1) (twistedRoot n₂ b j.2) v' *
          (twistedTorusCharacter (twistedRoot n₁ a j.1) (twistedRoot n₂ b j.2) v)⁻¹ /
          ((w 2 : ℂ) + w 1 * twistedRoot n₁ a j.1 + w 0 * (twistedRoot n₂ b j.2)⁻¹) := by
  set K := (twistedKasteleyn n₁ n₂ (fun e => w e.k) a b).map ((↑) : ℝ → ℂ)
  set χ : Fin n₁ × Fin n₂ → Fin n₁ × Fin n₂ → ℂ := fun j =>
    twistedTorusCharacter (twistedRoot n₁ a j.1) (twistedRoot n₂ b j.2)
  set ev : Fin n₁ × Fin n₂ → ℂ := fun j =>
    (w 2 : ℂ) + w 1 * twistedRoot n₁ a j.1 + w 0 * (twistedRoot n₂ b j.2)⁻¹
  have hn : ((n₁ : ℂ) * n₂) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n₁)) (Nat.cast_ne_zero.2 (NeZero.ne n₂))
  refine congrFun (congrFun (Matrix.inv_eq_right_inv (B := Matrix.of fun v' v =>
    ((n₁ : ℂ) * n₂)⁻¹ * ∑ j, χ j v' * (χ j v)⁻¹ / ev j) ?_) v') v
  ext u v
  have hK : ∀ j, ∑ v', K u v' * χ j v' = ev j * χ j u := fun j => by
    have := congrFun (twistedKasteleyn_mulVec_twistedTorusCharacter w (twistedRoot_pow a j.1)
      (twistedRoot_pow b j.2)) u
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    exact this
  calc (K * Matrix.of fun v' v => ((n₁ : ℂ) * n₂)⁻¹ * ∑ j, χ j v' * (χ j v)⁻¹ / ev j) u v
      = ((n₁ : ℂ) * n₂)⁻¹ * ∑ j, (∑ v', K u v' * χ j v') * (χ j v)⁻¹ / ev j := by
        simp only [Matrix.mul_apply, Matrix.of_apply, div_eq_mul_inv, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v' _ => by ring
    _ = ((n₁ : ℂ) * n₂)⁻¹ * ∑ j, χ j u * (χ j v)⁻¹ := by
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        rw [hK j, mul_assoc, mul_div_cancel_left₀ _ (hev j)]
    _ = (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℂ) u v := by
        rw [sum_twistedTorusCharacter_mul_inv, Matrix.one_apply]
        split_ifs
        · exact inv_mul_cancel₀ hn
        · exact mul_zero _

end TauCeti
