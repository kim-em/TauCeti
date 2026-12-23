/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Basic
import TauCeti.Analysis.Fourier.BooleanCube.Hypercontractivity
import scripts.DocRoles

set_option doc.verso true

/-!
# Vector-valued noise on the Boolean cube

The operator {forward (full := TauCeti.cubeNoise)}`cubeNoise` averages vectors using the scalar
Boolean noise kernel. It multiplies the Walsh coefficient at $`S` by $`\rho^{\# S}` and satisfies
the same semigroup law as scalar noise. For $`|\rho| \le 1`,
{forward (full := TauCeti.norm_cubeNoise_le)}`norm_cubeNoise_le` bounds the norm of the average by
scalar noise applied to the norms. Consequently it contracts every finite $`L^p` norm with
$`p \ge 1`, as well as the supremum norm. The real scalar action also covers complex normed spaces
by restriction of scalars; completeness is unnecessary.

The same domination transfers the scalar hypercontractive inequality: for $`p \le q` with $`1 < q`
and $`\rho^2 \cdot (q - 1) \le p - 1`, vector noise maps $`L^p` into $`L^q` contractively
({forward (full := TauCeti.cubeNorm_norm_cubeNoise_le_of_sq_mul_le)}`cubeNorm_norm_cubeNoise_le_of_sq_mul_le`).
Sums $`\sum_i \operatorname{walsh}(\{i\}, x) \cdot y(i)` of degree one are eigenfunctions with
eigenvalue $`\rho`
({forward (full := TauCeti.cubeNoise_sum_walsh_singleton_smul)}`cubeNoise_sum_walsh_singleton_smul`),
which turns hypercontractivity into moment comparisons for Rademacher sums.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces II_,
  Springer, 2017, §6.2, pp. 18–22.
* R. O'Donnell, _Analysis of Boolean Functions_, Cambridge University Press, 2014,
  Chapter 2.
-/

public section

open Finset Real
open scoped BigOperators

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]

section Algebra

variable [AddCommMonoid E] [Module ℝ E]

/-- Boolean noise acting on vector-valued functions through its real scalar kernel. -/
noncomputable def cubeNoise (ρ : ℝ) :
    ((ι → ZMod 2) → E) →ₗ[ℝ] (ι → ZMod 2) → E where
  toFun f x := ∑ y, noiseKernel ρ x y • f y
  map_add' f g := by ext x; simp [smul_add, sum_add_distrib]
  map_smul' c f := by ext x; simp [smul_sum, smul_comm c]

/-- The kernel formula for vector-valued Boolean noise. -/
lemma cubeNoise_apply (ρ : ℝ) (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) :
    cubeNoise ρ f x = ∑ y, noiseKernel ρ x y • f y := (rfl)

/-- Vector noise on real-valued functions agrees with scalar noise. -/
@[simp] lemma cubeNoise_real (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) :
    cubeNoise ρ f = noise ρ f := by
  ext x
  simp [cubeNoise_apply, noise_def]

/-- Vector noise fixes constant functions for every real parameter. -/
@[simp] lemma cubeNoise_const (ρ : ℝ) (v : E) :
    cubeNoise ρ (fun _ : ι → ZMod 2 ↦ v) = fun _ ↦ v := by
  ext x
  simp [cubeNoise_apply, ← sum_smul]

/-- At parameter one, vector noise is the identity. -/
@[simp] lemma cubeNoise_one_left (f : (ι → ZMod 2) → E) : cubeNoise 1 f = f := by
  ext x
  simp [cubeNoise_apply]

/-- Linear maps commute with vector-valued Boolean noise. -/
theorem _root_.LinearMap.map_cubeNoise {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (ρ : ℝ) (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) :
    L (cubeNoise ρ f x) = cubeNoise ρ (fun y ↦ L (f y)) x := by
  simp [cubeNoise_apply]

/-- The Walsh expansion of vector noise scales the coefficient of degree $`d` by $`\rho^d`. -/
theorem cubeNoise_eq_sum_walshCoeff (ρ : ℝ) (f : (ι → ZMod 2) → E)
    (x : ι → ZMod 2) :
    cubeNoise ρ f x = ∑ S, walsh S x • (ρ ^ #S • walshCoeff f S) := by
  rw [cubeNoise_apply]
  conv_lhs => arg 2; ext y; rw [← sum_walsh_smul_walshCoeff f y]
  simp_rw [smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul, ← noise_def, noise_walsh, Pi.smul_apply, smul_eq_mul,
    mul_comm (ρ ^ _)]

/-- Vector noise has the same Walsh multipliers as scalar noise. -/
@[simp] theorem walshCoeff_cubeNoise (ρ : ℝ) (f : (ι → ZMod 2) → E) (S : Finset ι) :
    walshCoeff (cubeNoise ρ f) S = ρ ^ #S • walshCoeff f S := by
  exact (eq_walshCoeff_of_forall_eq_sum (cubeNoise_eq_sum_walshCoeff ρ f) S).symm

/-- A single vector-valued Walsh term is an eigenfunction of vector noise. -/
@[simp] theorem cubeNoise_walsh_smul (ρ : ℝ) (S : Finset ι) (v : E) :
    cubeNoise ρ (fun x ↦ walsh S x • v) = fun x ↦ walsh S x • (ρ ^ #S • v) := by
  apply walshCoeff_injective
  ext T
  simp only [walshCoeff_cubeNoise, walshCoeff_walsh_smul]
  split_ifs with h <;> simp [h]

/-- Vector noise composes by multiplication of its parameters. -/
@[simp] theorem cubeNoise_cubeNoise (ρ σ : ℝ) (f : (ι → ZMod 2) → E) :
    cubeNoise ρ (cubeNoise σ f) = cubeNoise (ρ * σ) f := by
  apply walshCoeff_injective
  ext S
  simp [mul_pow, smul_smul]

/-- At parameter zero, vector noise is the constant function equal to the empty Walsh
coefficient, that is, the uniform mean. -/
@[simp] theorem cubeNoise_zero_left (f : (ι → ZMod 2) → E) :
    cubeNoise 0 f = fun _ ↦ walshCoeff f ∅ := by
  apply walshCoeff_injective
  ext S
  by_cases h : S = ∅ <;> simp [h]

/-- Negating the parameter translates the input point by the all-ones vector. -/
theorem cubeNoise_neg_left (ρ : ℝ) (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) :
    cubeNoise (-ρ) f x = cubeNoise ρ f (x + 1) := by
  simp [cubeNoise_apply, noiseKernel_neg_left]

/-- On a cube with no coordinates, vector noise is the identity for every parameter. -/
@[simp] theorem cubeNoise_of_isEmpty [IsEmpty ι] (ρ : ℝ) (f : (ι → ZMod 2) → E) :
    cubeNoise ρ f = f := by
  apply walshCoeff_injective
  ext S
  simp [S.eq_empty_of_isEmpty]

/-- Sums of degree one are eigenfunctions of vector noise with eigenvalue {lean}`ρ`. -/
@[simp] theorem cubeNoise_sum_walsh_singleton_smul (ρ : ℝ) (y : ι → E) :
    cubeNoise ρ (fun x ↦ ∑ i, walsh {i} x • y i) = fun x ↦ ρ • ∑ i, walsh {i} x • y i := by
  have h : (fun x ↦ ∑ i, walsh {i} x • y i) = ∑ i, fun x ↦ walsh {i} x • y i := by
    ext x
    simp [Finset.sum_apply]
  ext x
  simp [h, map_sum, Finset.sum_apply, smul_sum, smul_comm ρ]

end Algebra

section Norm

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a Markov noise kernel, the norm of a vector average is bounded by the scalar
average of the norms. -/
theorem norm_cubeNoise_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : (ι → ZMod 2) → E)
    (x : ι → ZMod 2) :
    ‖cubeNoise ρ f x‖ ≤ noise ρ (fun y ↦ ‖f y‖) x := by
  rw [cubeNoise_apply, noise_def]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun y _ ↦ by
    rw [norm_smul, Real.norm_of_nonneg (noiseKernel_nonneg hρ x y)])

/-- Vector noise contracts the supremum norm when its kernel is nonnegative. -/
theorem norm_cubeNoise_le_norm {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : (ι → ZMod 2) → E) :
    ‖cubeNoise ρ f‖ ≤ ‖f‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2
  intro x
  refine (norm_cubeNoise_le hρ f x).trans ?_
  rw [noise_def]
  calc ∑ y, noiseKernel ρ x y * ‖f y‖
      ≤ ∑ y, noiseKernel ρ x y * ‖f‖ :=
        sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm f y)
          (noiseKernel_nonneg hρ x y)
    _ = ‖f‖ := by rw [← sum_mul, sum_noiseKernel, one_mul]

/-- Absolute-value form of {name}`norm_cubeNoise_le`, as used by {name}`cubeNorm_mono`. -/
private theorem abs_norm_cubeNoise_le_abs_noise {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : (ι → ZMod 2) → E)
    (x : ι → ZMod 2) :
    |‖cubeNoise ρ f x‖| ≤ |noise ρ (fun y ↦ ‖f y‖) x| :=
  (abs_of_nonneg (norm_nonneg _)).le.trans ((norm_cubeNoise_le hρ f x).trans (le_abs_self _))

/-- Vector noise contracts every finite uniform $`L^p` norm for $`1 \le p`. -/
theorem cubeNorm_norm_cubeNoise_le {ρ p : ℝ} (hρ : |ρ| ≤ 1) (hp : 1 ≤ p)
    (f : (ι → ZMod 2) → E) :
    cubeNorm p (fun x ↦ ‖cubeNoise ρ f x‖) ≤ cubeNorm p (fun x ↦ ‖f x‖) :=
  (cubeNorm_mono (zero_le_one.trans hp) (abs_norm_cubeNoise_le_abs_noise hρ f)).trans
    (cubeNorm_noise_le_of_abs_le_one hρ hp (fun x ↦ ‖f x‖))

/-- *Hypercontractivity of vector-valued Boolean noise.* For $`p \le q` with $`1 < q` and
$`\rho^2 \cdot (q - 1) \le p - 1`, vector noise does not increase norms from $`L^p` to $`L^q` for
functions with values in any real seminormed space, with the same threshold as the scalar
inequality {name}`cubeNorm_noise_le`. -/
theorem cubeNorm_norm_cubeNoise_le_of_sq_mul_le {p q ρ : ℝ} (hpq : p ≤ q) (hq : 1 < q)
    (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) (f : (ι → ZMod 2) → E) :
    cubeNorm q (fun x ↦ ‖cubeNoise ρ f x‖) ≤ cubeNorm p (fun x ↦ ‖f x‖) := by
  have hρ₁ : |ρ| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith
  exact (cubeNorm_mono (by linarith) (abs_norm_cubeNoise_le_abs_noise hρ₁ f)).trans
    (cubeNorm_noise_le hpq hq hρ fun x ↦ ‖f x‖)

end Norm

end TauCeti
