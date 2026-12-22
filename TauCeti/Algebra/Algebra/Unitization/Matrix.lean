/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrices over a forced unitization congruent to the identity

Let $`A` be a possibly nonunital algebra over a commutative semiring $`R`, and $`A^+` =
{name}`Unitization` $`R` $`A` its forced unitization. A square matrix $`M` over $`A^+` splits
entrywise into a matrix of scalars $`\operatorname{map}(M, \operatorname{fst})` over $`R` and a
matrix of components $`\operatorname{map}(M, \operatorname{snd})` over $`A`. When the scalar part is
the identity matrix, $`M = 1 + x` for $`x = \operatorname{map}(M, \operatorname{snd})` read in
$`A \subseteq A^+`, and these matrices multiply through the quasi-product of $`M_n(A)`:
$`(1 + x) \cdot (1 + y) = 1 + (y + x + x \cdot y)`.

## Main results

* {forward}`Matrix.one_add_map_inr_map_snd`: a matrix with identity scalar part is $`1 + x`.
* {forward}`Matrix.one_add_map_inr_mul_one_add_map_inr`:
  $`(1 + x) \cdot (1 + y) = 1 + (y + x + x \cdot y)`.
* {forward}`Matrix.map_snd_mul_of_map_fst_eq_one`: the components in $`A` of a product of matrices
  with identity scalar part form the quasi-product of their components.
* {forward}`Matrix.map_snd_add_map_snd_add_mul_eq_zero`: the components in $`A` of mutually inverse
  matrices with identity scalar part are quasi-inverse.
* {forward}`Matrix.map_starMap_one_add_map_inr`: the unitization of a star homomorphism $`\varphi`
  sends $`1 + x` to $`1 + \varphi(x)`.
* {forward}`Matrix.map_starMap_eq_mul_of_orthogonal`: on a matrix with identity scalar part, the
  unitization of an orthogonal sum $`\chi = \varphi + \psi` of star homomorphisms acts as the
  product of the unitizations of $`\varphi` and $`\psi`.
-/

public section

open Unitization

namespace Matrix

variable {R A n : Type*} [CommSemiring R] [NonUnitalSemiring A] [DecidableEq n]

/-- A matrix over $`A^+` whose scalar part is the identity is $`1 + x`, for $`x` its matrix of
components in {lean}`A`. -/
theorem one_add_map_inr_map_snd {M : Matrix n n (Unitization R A)}
    (hM : M.map (fun x ↦ x.fst) = 1) :
    1 + (M.map fun x ↦ x.snd).map ((↑) : A → Unitization R A) = M := by
  ext i j : 1
  have h := congr_fun₂ hM i j
  simp only [map_apply, Matrix.one_apply] at h
  refine Unitization.ext ?_ ?_ <;> by_cases hij : i = j <;> simp_all

/-- The scalar part of $`1 + x`, for a matrix {lean}`x` over {lean}`A`, is the identity matrix. -/
@[simp]
theorem map_fst_one_add_map_inr (x : Matrix n n A) :
    (1 + x.map ((↑) : A → Unitization R A)).map (fun x ↦ x.fst) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The matrix of components in {lean}`A` of $`1 + x`, for a matrix {lean}`x` over {lean}`A`, is
{lean}`x`. -/
@[simp]
theorem map_snd_one_add_map_inr (x : Matrix n n A) :
    (1 + x.map ((↑) : A → Unitization R A)).map (fun x ↦ x.snd) = x := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- The identity matrix over $`A^+` has zero components in {lean}`A`. -/
@[simp]
theorem map_snd_one : (1 : Matrix n n (Unitization R A)).map (fun x ↦ x.snd) = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

section StarMap

variable {B : Type*} [StarRing R] [StarRing A] [Module R A] [SMulCommClass R A A]
  [IsScalarTower R A A] [NonUnitalSemiring B] [StarRing B] [Module R B] [SMulCommClass R B B]
  [IsScalarTower R B B] [StarModule R B]

/-- The unitization {lean}`starMap φ` of a star homomorphism {lean}`φ : A →⋆ₙₐ[R] B`, applied to the
entries of $`1 + x` for a matrix {lean}`x` over {lean}`A`, is $`1 + \varphi(x)`. -/
@[simp]
theorem map_starMap_one_add_map_inr (φ : A →⋆ₙₐ[R] B) (x : Matrix n n A) :
    (1 + x.map ((↑) : A → Unitization R A)).map (starMap φ) =
      1 + (x.map φ).map ((↑) : B → Unitization R B) := by
  ext i j : 1
  by_cases hij : i = j <;> simp [hij]

end StarMap

variable [Fintype n] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- The product of $`1 + x` and $`1 + y`, for matrices {lean}`x` and {lean}`y` over {lean}`A`, is
$`1 + (y + x + x \cdot y)`, with the quasi-product of {lean}`x` and {lean}`y`. -/
theorem one_add_map_inr_mul_one_add_map_inr (x y : Matrix n n A) :
    (1 + x.map ((↑) : A → Unitization R A)) * (1 + y.map (↑)) =
      1 + (y + x + x * y).map (↑) := by
  -- `Matrix.map_mul` for `inrNonUnitalAlgHom R A`, whose underlying function is `inr` by
  -- definition (Mathlib states no `coe_inrNonUnitalAlgHom` lemma).
  have hmul : x.map ((↑) : A → Unitization R A) * y.map (↑) = (x * y).map (↑) :=
    (Matrix.map_mul (L := x) (M := y) (f := inrNonUnitalAlgHom R A)).symm
  rw [Matrix.map_add _ (inr_add R), Matrix.map_add _ (inr_add R), ← hmul]
  simp only [mul_add, add_mul, one_mul, mul_one]
  abel

/-- The components in {lean}`A` of a product of matrices with identity scalar part form the
quasi-product of the components. -/
theorem map_snd_mul_of_map_fst_eq_one {M N : Matrix n n (Unitization R A)}
    (hM : M.map (fun x ↦ x.fst) = 1) (hN : N.map (fun x ↦ x.fst) = 1) :
    (M * N).map (fun x ↦ x.snd) =
      N.map (fun x ↦ x.snd) + M.map (fun x ↦ x.snd) +
        M.map (fun x ↦ x.snd) * N.map (fun x ↦ x.snd) := by
  conv_lhs => rw [← one_add_map_inr_map_snd hM, ← one_add_map_inr_map_snd hN]
  rw [one_add_map_inr_mul_one_add_map_inr, map_snd_one_add_map_inr]

/-- If $`M \cdot N = 1` for matrices with identity scalar part, their components in {lean}`A` are
quasi-inverse: $`y + x + x \cdot y = 0` for $`x = \operatorname{map}(M, \operatorname{snd})` and
$`y = \operatorname{map}(N, \operatorname{snd})`. -/
theorem map_snd_add_map_snd_add_mul_eq_zero {M N : Matrix n n (Unitization R A)}
    (hM : M.map (fun x ↦ x.fst) = 1) (hN : N.map (fun x ↦ x.fst) = 1) (hMN : M * N = 1) :
    N.map (fun x ↦ x.snd) + M.map (fun x ↦ x.snd) +
      M.map (fun x ↦ x.snd) * N.map (fun x ↦ x.snd) = 0 := by
  rw [← map_snd_mul_of_map_fst_eq_one hM hN, hMN, map_snd_one]

section StarMap

variable {B : Type*} [StarRing R] [StarRing A] [NonUnitalSemiring B] [StarRing B] [Module R B]
  [IsScalarTower R B B] [SMulCommClass R B B] [StarModule R B]

/-- On a matrix over $`A^+` with identity scalar part, the unitization of an orthogonal sum
$`\chi = \varphi + \psi` of star homomorphisms acts as the product of the unitizations of {lean}`φ`
and {lean}`ψ`:
$`1 + \chi(x) = 1 + (\psi(x) + \varphi(x) + \varphi(x) \psi(x)) = (1 + \varphi(x)) (1 + \psi(x))`.
-/
theorem map_starMap_eq_mul_of_orthogonal {φ ψ χ : A →⋆ₙₐ[R] B} (hχ : ∀ a, χ a = φ a + ψ a)
    (hφψ : ∀ a b, φ a * ψ b = 0) {M : Matrix n n (Unitization R A)}
    (hM : M.map (fun x ↦ x.fst) = 1) :
    M.map (starMap χ) = M.map (starMap φ) * M.map (starMap ψ) := by
  set N := M.map fun x ↦ x.snd
  have hN (θ : A →⋆ₙₐ[R] B) :
      M.map (starMap θ) = 1 + (N.map θ).map ((↑) : B → Unitization R B) := by
    conv_lhs => rw [← one_add_map_inr_map_snd hM]
    ext i j : 1
    by_cases hij : i = j <;> simp [N, hij]
  have hsum : N.map χ = N.map φ + N.map ψ := by
    ext i j
    simp [hχ]
  have hXY : N.map φ * N.map ψ = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.map_apply, hφψ, Finset.sum_const_zero, Matrix.zero_apply]
  rw [hN χ, hN φ, hN ψ, one_add_map_inr_mul_one_add_map_inr, hXY, add_zero, add_comm (N.map ψ),
    hsum]

end StarMap

end Matrix
