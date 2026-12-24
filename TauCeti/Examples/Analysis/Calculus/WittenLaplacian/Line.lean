/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Pi
public import TauCeti.Analysis.Calculus.WittenLaplacian.Quadratic
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the Witten Laplacian of $`\pm x^2` on the line

On the line $`\mathbb{R} = \mathbb{R}^{\operatorname{Fin} 1}` a form is
$`\varphi = \varphi_\emptyset + \varphi_{0}\, dx`, and the Witten Laplacian
$`\Delta_t = d_t d_t^* + d_t^* d_t` of $`f` ({name}`TauCeti.euclideanWittenLaplacian`) is a scalar
operator on each of the two coefficients. These examples compute it for the minimum $`f = x^2` and
the maximum $`f = -x^2`, the one-dimensional models of Witten's argument, and check the signs that a
wrong convention would flip.

* *Degree zero, $`f = x^2`.* $`\Delta_t` acts on $`\varphi_\emptyset` as
  $`-\partial^2 + 4t^2 x^2 - 2t`, and annihilates the Gaussian $`e^{-t x^2}`: the term $`-2t` coming
  from the Hessian $`f'' = 2` exactly cancels the ground-state energy $`2t` of the oscillator
  $`-\partial^2 + 4t^2 x^2`.
* *Degree one, $`f = x^2`.* $`\Delta_t` acts on $`\varphi_0` as $`-\partial^2 + 4t^2 x^2 + 2t`, so
  $`e^{-t x^2} dx` is an eigenform with eigenvalue $`4t`, not $`0`, for $`t > 0`.
* *$`f = -x^2`.* The signs are exchanged. The Gaussian one-form $`e^{-t x^2} dx` is annihilated, and
  the Gaussian function has eigenvalue $`4t`. For $`t > 0` the Hermite eigenforms of eigenvalue $`0`
  are exactly the multiples of $`e^{-t x^2} dx`, in degree $`1`, which is the Morse index of $`-x^2`
  at its critical point $`0`.
* *$`t = 0`.* Witten's differential $`d_t = d + t df \land` of either function reduces to the
  exterior derivative $`d`: in one dimension
  $`d_t \varphi = (\partial\varphi_\emptyset + t f' \varphi_\emptyset)\, dx`, with $`f' = \pm2x`.

The Gaussians are the forms {forward_lean}`TauCeti.Examples.WittenLaplacianLine.gaussianForm t s`,
equal to $`e^{-t x^2} dx^s`. The general statements specialized here are the harmonic-oscillator
model {name}`TauCeti.euclideanWittenLaplacian_diagonalQuadratic_apply`, the eigenform equation
{name}`TauCeti.euclideanWittenLaplacian_diagonalQuadraticWittenEigenform`, the kernel criterion
{name}`TauCeti.diagonalQuadraticWittenEigenvalue_eq_zero_iff` and
{name}`TauCeti.morseIndex_diagonalQuadratic`.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692, §2.
-/

public section

open Real

namespace TauCeti.Examples.WittenLaplacianLine

/-- $`x^2` on the line is the diagonal quadratic function with Hessian eigenvalue $`2`. -/
theorem sq_eq_diagonalQuadratic :
    (fun x : Fin 1 → ℝ ↦ x 0 ^ 2) = diagonalQuadratic fun _ ↦ 2 := by
  funext x
  simp only [diagonalQuadratic_apply, Fin.sum_univ_one]
  ring

/-- $`-x^2` on the line is the diagonal quadratic function with Hessian eigenvalue $`-2`. -/
theorem neg_sq_eq_diagonalQuadratic :
    (fun x : Fin 1 → ℝ ↦ -x 0 ^ 2) = diagonalQuadratic fun _ ↦ -2 := by
  funext x
  simp only [diagonalQuadratic_apply, Fin.sum_univ_one]
  ring

/-- The Gaussian form $`e^{-t x^2} dx^s` on the line: the function $`e^{-t x^2}` for
$`s = \emptyset` and the one-form $`e^{-t x^2} dx` for {lean}`s = {0}`. -/
noncomputable def gaussianForm (t : ℝ) (s : Finset (Fin 1)) : (Fin 1 → ℝ) → Finset (Fin 1) → ℝ :=
  fun x ↦ exp (-(t * x 0 ^ 2)) • Pi.single s 1

theorem gaussianForm_apply (t : ℝ) (s : Finset (Fin 1)) (x : Fin 1 → ℝ) :
    gaussianForm t s x = exp (-(t * x 0 ^ 2)) • Pi.single s 1 :=
  (rfl)

/-- At the origin the coefficient of $`dx^s` in the Gaussian $`e^{-t x^2} dx^s` is $`1`; in
particular the Gaussian is a nonzero form. -/
@[simp]
theorem gaussianForm_zero_self (t : ℝ) (s : Finset (Fin 1)) : gaussianForm t s 0 s = 1 := by
  simp [gaussianForm_apply]

/-- For $`t \ge 0` and $`|a| = 2`, the Gaussian $`e^{-t x^2} dx^s` is a constant multiple of the
ground state $`\Psi_{0,s}` of the oscillator model of $`a x^2 / 2`. -/
theorem gaussianForm_eq_smul_diagonalQuadraticWittenEigenform {a : Fin 1 → ℝ} (ha : |a 0| = 2)
    {t : ℝ} (ht : 0 ≤ t) (s : Finset (Fin 1)) :
    gaussianForm t s = √(√π) • diagonalQuadraticWittenEigenform a t 0 s := by
  funext x
  have hπ : √(√π) ≠ 0 := (sqrt_pos.2 (sqrt_pos.2 pi_pos)).ne'
  simp only [gaussianForm_apply, Pi.smul_apply, diagonalQuadraticWittenEigenform_zero_apply a ht,
    Fin.sum_univ_one, ha, Fintype.card_fin, pow_one, smul_smul, mul_div_cancel₀ _ hπ]
  congr 2
  ring

/-- For $`t \ge 0`, the Witten Laplacian of $`a x^2 / 2` with $`|a| = 2` multiplies the Gaussian
$`e^{-t x^2} dx^s` by the eigenvalue of the ground state in degree {lean}`s`. -/
theorem euclideanWittenLaplacian_gaussianForm {a : Fin 1 → ℝ} (ha : |a 0| = 2) {t : ℝ}
    (ht : 0 ≤ t) (s : Finset (Fin 1)) :
    euclideanWittenLaplacian (diagonalQuadratic a) t (gaussianForm t s) =
      diagonalQuadraticWittenEigenvalue a t 0 s • gaussianForm t s := by
  rw [gaussianForm_eq_smul_diagonalQuadraticWittenEigenform ha ht,
    euclideanWittenLaplacian_const_smul,
    euclideanWittenLaplacian_diagonalQuadraticWittenEigenform a ht, smul_comm]

/-! ### The minimum $`f = x^2` -/

/-- *Degree zero, `f = x²`.* On the coefficient of a function the Witten Laplacian of `x²` is
the operator `-∂² + 4t² x² - 2t`. -/
example {φ : (Fin 1 → ℝ) → Finset (Fin 1) → ℝ} {x : Fin 1 → ℝ} (hφ : ContDiffAt ℝ 2 φ x)
    (t : ℝ) :
    euclideanWittenLaplacian (fun y ↦ y 0 ^ 2) t φ x ∅ =
      -fderiv ℝ (fderiv ℝ φ) x (Pi.single 0 1) (Pi.single 0 1) ∅ + 4 * t ^ 2 * x 0 ^ 2 * φ x ∅ -
        2 * t * φ x ∅ := by
  rw [sq_eq_diagonalQuadratic, euclideanWittenLaplacian_diagonalQuadratic_apply hφ]
  simp only [Fin.sum_univ_one, Finset.notMem_empty, ite_false]
  ring

/-- *The Gaussian is a zero mode in degree zero.* For `t ≥ 0`, the Witten Laplacian of `x²`
annihilates `e^{-t x²}`: the Hessian term `-2t` cancels the ground-state energy `2t`. -/
example {t : ℝ} (ht : 0 ≤ t) :
    euclideanWittenLaplacian (fun y ↦ y 0 ^ 2) t (gaussianForm t ∅) = 0 := by
  rw [sq_eq_diagonalQuadratic, euclideanWittenLaplacian_gaussianForm (by simp) ht,
    diagonalQuadraticWittenEigenvalue_zero]
  simp

/-- *Degree one, `f = x²`.* On the coefficient of `dx` the Witten Laplacian of `x²` is the
operator `-∂² + 4t² x² + 2t`. -/
example {φ : (Fin 1 → ℝ) → Finset (Fin 1) → ℝ} {x : Fin 1 → ℝ} (hφ : ContDiffAt ℝ 2 φ x)
    (t : ℝ) :
    euclideanWittenLaplacian (fun y ↦ y 0 ^ 2) t φ x {0} =
      -fderiv ℝ (fderiv ℝ φ) x (Pi.single 0 1) (Pi.single 0 1) {0} +
        4 * t ^ 2 * x 0 ^ 2 * φ x {0} + 2 * t * φ x {0} := by
  rw [sq_eq_diagonalQuadratic, euclideanWittenLaplacian_diagonalQuadratic_apply hφ]
  simp only [Fin.sum_univ_one, Finset.mem_singleton, ite_true]
  ring

/-- *The Gaussian one-form has eigenvalue `4t` for `x²`.* For `t ≥ 0`, the Witten Laplacian of
`x²` maps `e^{-t x²} dx` to `4t e^{-t x²} dx`. -/
example {t : ℝ} (ht : 0 ≤ t) :
    euclideanWittenLaplacian (fun y ↦ y 0 ^ 2) t (gaussianForm t {0}) =
      (4 * t) • gaussianForm t {0} := by
  rw [sq_eq_diagonalQuadratic, euclideanWittenLaplacian_gaussianForm (by simp) ht,
    diagonalQuadraticWittenEigenvalue_zero]
  congr 1
  norm_num
  ring

/-- *`4t` rather than `0`.* For `t > 0` the Witten Laplacian of `x²` does not annihilate the
Gaussian one-form `e^{-t x²} dx`. -/
example {t : ℝ} (ht : 0 < t) :
    euclideanWittenLaplacian (fun y ↦ y 0 ^ 2) t (gaussianForm t {0}) ≠ 0 := by
  rw [sq_eq_diagonalQuadratic, euclideanWittenLaplacian_gaussianForm (by simp) ht.le,
    diagonalQuadraticWittenEigenvalue_zero]
  intro h
  have h₀ := congr_fun (congr_fun h 0) {0}
  norm_num at h₀
  linarith

/-! ### The maximum $`f = -x^2` -/

/-- *The Gaussian one-form is a zero mode of `-x²`.* For `t ≥ 0`, the Witten Laplacian of
`-x²` annihilates `e^{-t x²} dx`. -/
example {t : ℝ} (ht : 0 ≤ t) :
    euclideanWittenLaplacian (fun y ↦ -y 0 ^ 2) t (gaussianForm t {0}) = 0 := by
  rw [neg_sq_eq_diagonalQuadratic, euclideanWittenLaplacian_gaussianForm (by simp) ht,
    diagonalQuadraticWittenEigenvalue_zero]
  simp

/-- *The Gaussian function has eigenvalue `4t` for `-x²`.* For `t ≥ 0`, the Witten Laplacian
of `-x²` maps `e^{-t x²}` to `4t e^{-t x²}`. -/
example {t : ℝ} (ht : 0 ≤ t) :
    euclideanWittenLaplacian (fun y ↦ -y 0 ^ 2) t (gaussianForm t ∅) =
      (4 * t) • gaussianForm t ∅ := by
  rw [neg_sq_eq_diagonalQuadratic, euclideanWittenLaplacian_gaussianForm (by simp) ht,
    diagonalQuadraticWittenEigenvalue_zero]
  congr 1
  norm_num
  ring

/-- *The Gaussian function is not a zero mode of `-x²`.* For `t > 0` the Witten Laplacian of
`-x²` does not annihilate the Gaussian function `e^{-t x²}`. -/
example {t : ℝ} (ht : 0 < t) :
    euclideanWittenLaplacian (fun y ↦ -y 0 ^ 2) t (gaussianForm t ∅) ≠ 0 := by
  rw [neg_sq_eq_diagonalQuadratic, euclideanWittenLaplacian_gaussianForm (by simp) ht.le,
    diagonalQuadraticWittenEigenvalue_zero]
  intro h
  have h₀ := congr_fun (congr_fun h 0) ∅
  norm_num at h₀
  linarith

/-- The Morse index of `-x²` at its critical point `0` is `1`. -/
example : morseIndex (fun y : Fin 1 → ℝ ↦ -y 0 ^ 2) 0 = 1 := by
  rw [neg_sq_eq_diagonalQuadratic, morseIndex_diagonalQuadratic]
  simp

/-- *The zero modes of `-x²` sit in the degree of its Morse index.* For `t > 0`, a Hermite
eigenform `Ψ_{k,s}` of the Witten Laplacian of `-x²` has eigenvalue `0` exactly when it is the
ground state `k = 0` in degree one, `s = {0}`, that is a multiple of `e^{-t x²} dx`. -/
example {t : ℝ} (ht : 0 < t) (k : Fin 1 → ℕ) (s : Finset (Fin 1)) :
    diagonalQuadraticWittenEigenvalue (fun _ ↦ -2) t k s = 0 ↔ k = 0 ∧ s = {0} := by
  rw [diagonalQuadraticWittenEigenvalue_eq_zero_iff (fun _ ↦ by norm_num) ht]
  have : (Finset.univ.filter fun _ : Fin 1 ↦ (-2 : ℝ) < 0) = {0} := by ext i; fin_cases i; simp
  rw [this]

/-! ### Witten's differential at $`t = 0` -/

/-- In one dimension the Witten differential of `x²` is `d_t φ = (∂φ + 2t x φ) dx`, placed in the
`dx` coefficient by exterior multiplication. -/
example (t : ℝ) (φ : (Fin 1 → ℝ) → Finset (Fin 1) → ℝ) (x : Fin 1 → ℝ) :
    euclideanWittenExtDeriv (fun y ↦ y 0 ^ 2) t φ x =
      (Pi.basisFun ℝ (Fin 1)).exteriorCreation 0
        (fderiv ℝ φ x (Pi.single 0 1) + (2 * t * x 0) • φ x) := by
  rw [sq_eq_diagonalQuadratic, euclideanWittenExtDeriv_apply, Fin.sum_univ_one,
    fderiv_diagonalQuadratic_apply_single]
  congr 3
  ring

/-- In one dimension the Witten differential of `-x²` is `d_t φ = (∂φ - 2t x φ) dx`. -/
example (t : ℝ) (φ : (Fin 1 → ℝ) → Finset (Fin 1) → ℝ) (x : Fin 1 → ℝ) :
    euclideanWittenExtDeriv (fun y ↦ -y 0 ^ 2) t φ x =
      (Pi.basisFun ℝ (Fin 1)).exteriorCreation 0
        (fderiv ℝ φ x (Pi.single 0 1) + (-(2 * t * x 0)) • φ x) := by
  rw [neg_sq_eq_diagonalQuadratic, euclideanWittenExtDeriv_apply, Fin.sum_univ_one,
    fderiv_diagonalQuadratic_apply_single]
  congr 3
  ring

/-- *At `t = 0` both conjugated differentials are the exterior derivative.* The Witten
differentials of `x²` and of `-x²` both reduce to `d φ = ∂φ dx`. -/
example (φ : (Fin 1 → ℝ) → Finset (Fin 1) → ℝ) :
    euclideanWittenExtDeriv (fun y ↦ y 0 ^ 2) 0 φ =
        (fun x ↦ (Pi.basisFun ℝ (Fin 1)).exteriorCreation 0 (fderiv ℝ φ x (Pi.single 0 1))) ∧
      euclideanWittenExtDeriv (fun y ↦ -y 0 ^ 2) 0 φ =
        (fun x ↦ (Pi.basisFun ℝ (Fin 1)).exteriorCreation 0 (fderiv ℝ φ x (Pi.single 0 1))) := by
  constructor <;>
  · funext x
    rw [euclideanWittenExtDeriv_zero_apply, Fin.sum_univ_one]

end TauCeti.Examples.WittenLaplacianLine

end
