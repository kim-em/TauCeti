/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.Fourier.ZMod.CirculantNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Stencils, their symbols and their matrices on periodic grids

A constant-coefficient finite difference operator on the line is given by a _stencil_, a finitely
supported {forward_lean (ns := TauCeti)}`(a : ℤ →₀ ℂ)`: it sends a grid function $`u` to
$`j \mapsto \sum_m a_m u(j + m)`. This file sets up the two objects of von Neumann's stability
analysis of such operators.

* The _symbol_ {forward_lean}`TauCeti.stencilSymbol a θ` $`= \sum_m a_m e^{im\theta}`, a
  $`2\pi`-periodic trigonometric polynomial: the factor by which the operator multiplies the
  Fourier mode $`j \mapsto e^{ij\theta}`.
* The _stencil matrix_ {forward_lean}`TauCeti.stencilMatrix a N`, the matrix of the operator on the
  periodic grid {forward_lean}`ZMod N`. It is the circulant matrix whose first column has entry
  $`\sum \{a_m : -m \equiv r\}` at $`r`.

The discrete Fourier transform of that first column at {forward_lean (ns := TauCeti)}`(k : ZMod N)`
is the symbol at the grid frequency $`\theta_k = 2\pi \operatorname{val}(k) / N`, so the character
$`j \mapsto e^{2\pi i j k/N}` is an eigenvector of the stencil matrix with eigenvalue
$`\rho_a(\theta_k)`. For a two-level scheme $`B u^{n+1} = A u^n` with stencils $`b` and $`a` and a
symbol $`\rho_b` without zeros at the grid frequencies, the $`\mathcal{l}^2` operator norm of the
$`n`-th power of its step matrix $`B^{-1} A` is therefore the $`n`-th power of the largest modulus
of the amplification factor $`\rho_a / \rho_b` at the grid frequencies.

## Main definitions

* {forward_lean}`TauCeti.stencilSymbol a θ`: the symbol $`\sum_m a_m e^{im\theta}` of the stencil
  $`a`.
* {forward_lean}`TauCeti.stencilMatrix a N`: the matrix of the stencil $`a` on
  {forward_lean}`ZMod N`.

## Main results

* {forward}`TauCeti.stencilMatrix_mulVec_apply`: the stencil matrix sends $`u` to
  $`j \mapsto \sum_m a_m u(j + m)`.
* {forward}`TauCeti.stencilMatrix_mulVec_stdAddChar_mul`: the characters are eigenvectors of the
  stencil matrix, with the symbol at the grid frequencies as eigenvalues.
* {forward}`TauCeti.norm_toEuclideanCLM_inv_stencilMatrix_mul_stencilMatrix_pow`: the
  $`\mathcal{l}^2` operator norm of $`(B^{-1} A)^n` on {forward_lean}`ZMod N` is the $`n`-th power
  of the largest modulus of $`\rho_a(\theta_k) / \rho_b(\theta_k)`.
* {forward}`TauCeti.norm_toEuclideanCLM_stencilMatrix_pow`: the same for an explicit scheme,
  $`B = 1`.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, unpublished text, 1996, Theorems 3.3 and 3.4, pp. 138 and 141, and §4.4.
-/

public section

open Matrix Real

namespace TauCeti

/-! ### The symbol of a stencil -/

/-- The symbol of the stencil {lean}`a`: the trigonometric polynomial
$`\theta \mapsto \sum_m a_m e^{im\theta}`. -/
noncomputable def stencilSymbol (a : ℤ →₀ ℂ) (θ : ℝ) : ℂ :=
  a.sum fun m c => c * Complex.exp (m * θ * Complex.I)

/-- The symbol at {lean}`θ` is the linear combination of the Fourier modes $`e^{im\theta}` with the
coefficients of the stencil. -/
theorem stencilSymbol_eq_linearCombination (a : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol a θ =
      Finsupp.linearCombination ℂ (fun m : ℤ => Complex.exp (m * θ * Complex.I)) a := by
  simp [stencilSymbol, Finsupp.linearCombination_apply]

@[simp]
theorem stencilSymbol_zero (θ : ℝ) : stencilSymbol 0 θ = 0 := by
  simp [stencilSymbol]

@[simp]
theorem stencilSymbol_single (m : ℤ) (c : ℂ) (θ : ℝ) :
    stencilSymbol (Finsupp.single m c) θ = c * Complex.exp (m * θ * Complex.I) := by
  simp [stencilSymbol]

@[simp]
theorem stencilSymbol_add (a b : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol (a + b) θ = stencilSymbol a θ + stencilSymbol b θ := by
  simp only [stencilSymbol_eq_linearCombination, map_add]

@[simp]
theorem stencilSymbol_neg (a : ℤ →₀ ℂ) (θ : ℝ) : stencilSymbol (-a) θ = -stencilSymbol a θ := by
  simp only [stencilSymbol_eq_linearCombination, map_neg]

@[simp]
theorem stencilSymbol_sub (a b : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol (a - b) θ = stencilSymbol a θ - stencilSymbol b θ := by
  simp only [stencilSymbol_eq_linearCombination, map_sub]

@[simp]
theorem stencilSymbol_smul (c : ℂ) (a : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol (c • a) θ = c * stencilSymbol a θ := by
  simp only [stencilSymbol_eq_linearCombination, map_smul, smul_eq_mul]

/-- The symbol of a stencil is a trigonometric polynomial, hence continuous. -/
@[fun_prop]
theorem continuous_stencilSymbol (a : ℤ →₀ ℂ) : Continuous (stencilSymbol a) := by
  unfold stencilSymbol Finsupp.sum
  fun_prop

/-- The symbol of a stencil has period $`2\pi`. -/
theorem stencilSymbol_periodic (a : ℤ →₀ ℂ) : Function.Periodic (stencilSymbol a) (2 * π) := by
  intro θ
  unfold stencilSymbol Finsupp.sum
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  have h : (m : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * Complex.I =
      m * θ * Complex.I + m * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### The matrix of a stencil on a periodic grid -/

/-- The matrix of the stencil {lean}`a` on the periodic grid {lean}`ZMod N`, which sends $`u` to
$`j \mapsto \sum_m a_m u(j + m)` ({forward}`TauCeti.stencilMatrix_mulVec_apply`): the circulant
matrix whose first column has entry $`\sum \{a_m : -m \equiv r\}` at $`r`. -/
noncomputable def stencilMatrix (a : ℤ →₀ ℂ) (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  circulant ⇑(a.mapDomain fun m : ℤ => ((-m : ℤ) : ZMod N))

theorem stencilMatrix_eq_circulant (a : ℤ →₀ ℂ) (N : ℕ) :
    stencilMatrix a N = circulant ⇑(a.mapDomain fun m : ℤ => ((-m : ℤ) : ZMod N)) := by
  rw [stencilMatrix]

variable {N : ℕ}

@[simp]
theorem stencilMatrix_zero : stencilMatrix 0 N = 0 := by
  simp [stencilMatrix_eq_circulant, circulant_zero]

theorem stencilMatrix_single (m : ℤ) (c : ℂ) :
    stencilMatrix (Finsupp.single m c) N = circulant (Pi.single ((-m : ℤ) : ZMod N) c) := by
  classical
  rw [stencilMatrix_eq_circulant, Finsupp.mapDomain_single, Finsupp.coe_single]

/-- The stencil $`\delta_0` acts as the identity. -/
@[simp]
theorem stencilMatrix_single_zero_one : stencilMatrix (Finsupp.single 0 1) N = 1 := by
  classical
  rw [stencilMatrix_single, neg_zero, Int.cast_zero, circulant_single_one]

@[simp]
theorem stencilMatrix_add (a b : ℤ →₀ ℂ) :
    stencilMatrix (a + b) N = stencilMatrix a N + stencilMatrix b N := by
  simp only [stencilMatrix_eq_circulant, Finsupp.mapDomain_add, FunLike.coe_add, circulant_add]

@[simp]
theorem stencilMatrix_sub (a b : ℤ →₀ ℂ) :
    stencilMatrix (a - b) N = stencilMatrix a N - stencilMatrix b N := by
  simp only [stencilMatrix_eq_circulant, Finsupp.mapDomain_sub, FunLike.coe_sub, circulant_sub]

@[simp]
theorem stencilMatrix_neg (a : ℤ →₀ ℂ) : stencilMatrix (-a) N = -stencilMatrix a N := by
  rw [← zero_sub, stencilMatrix_sub, stencilMatrix_zero, zero_sub]

@[simp]
theorem stencilMatrix_smul (c : ℂ) (a : ℤ →₀ ℂ) :
    stencilMatrix (c • a) N = c • stencilMatrix a N := by
  simp only [stencilMatrix_eq_circulant, Finsupp.mapDomain_smul, FunLike.coe_smul, circulant_smul]

variable [NeZero N]

/-- The stencil matrix of {lean}`a` sends a grid function {lean}`u` on {lean}`ZMod N` to
$`j \mapsto \sum_m a_m u(j + m)`. -/
theorem stencilMatrix_mulVec_apply (a : ℤ →₀ ℂ) (u : ZMod N → ℂ) (j : ZMod N) :
    (stencilMatrix a N *ᵥ u) j = a.sum fun m c => c * u (j + m) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [stencilMatrix_add, add_mulVec, Pi.add_apply, ha, hb,
      Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  | single m c =>
    have h (x : ZMod N) : j - x = ((-m : ℤ) : ZMod N) ↔ j + m = x := by
      push_cast
      constructor <;> intro h <;> linear_combination h
    rw [stencilMatrix_single, Finsupp.sum_single_index (zero_mul _)]
    simp only [mulVec, dotProduct, circulant_apply, Pi.single_apply, h, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The discrete Fourier transform of the first column of the stencil matrix of {lean}`a` is the
symbol of {lean}`a` at the grid frequencies: its value at {lean}`k : ZMod N` is
$`\rho_a(2\pi \operatorname{val}(k) / N)`.
-/
theorem dft_mapDomain_neg_intCast (a : ℤ →₀ ℂ) (k : ZMod N) :
    ZMod.dft ⇑(a.mapDomain fun m : ℤ => ((-m : ℤ) : ZMod N)) k =
      stencilSymbol a (2 * π * k.val / N) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, FunLike.coe_add, map_add, Pi.add_apply, ha, hb, stencilSymbol_add]
  | single m c =>
    have hmk : -(((-m : ℤ) : ZMod N) * k) = ((m * k.val : ℤ) : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    simp only [Finsupp.mapDomain_single, Finsupp.coe_single, dft_single, hmk,
      ZMod.stdAddChar_coe, stencilSymbol_single, smul_eq_mul, mul_comm c]
    congr 1
    push_cast
    field_simp

/-- The character $`j \mapsto e^{2\pi i j k/N}` on {lean}`ZMod N` is an eigenvector of the stencil
matrix of {lean}`a`, with eigenvalue the symbol of {lean}`a` at the grid frequency
$`2\pi \operatorname{val}(k) / N`. -/
theorem stencilMatrix_mulVec_stdAddChar_mul (a : ℤ →₀ ℂ) (k : ZMod N) :
    stencilMatrix a N *ᵥ (fun j => (ZMod.stdAddChar (j * k) : ℂ)) =
      stencilSymbol a (2 * π * k.val / N) • fun j => (ZMod.stdAddChar (j * k) : ℂ) := by
  rw [stencilMatrix_eq_circulant, circulant_mulVec_stdAddChar_mul, dft_mapDomain_neg_intCast]

/-- *The $`\mathcal{l}^2` norm of the powers of a two-level scheme on a periodic grid.* If the
symbol of {lean}`b` does not vanish at the grid frequencies
$`\theta_k = 2\pi \operatorname{val}(k) / N`, the $`\mathcal{l}^2` operator norm of the {lean}`n`-th
power of the step matrix $`B^{-1} A` of the scheme $`B u^{n+1} = A u^n` on {lean}`ZMod N` is the
{lean}`n`-th power of the largest modulus of the amplification factor
$`\rho_a(\theta_k) / \rho_b(\theta_k)`. -/
theorem norm_toEuclideanCLM_inv_stencilMatrix_mul_stencilMatrix_pow (a b : ℤ →₀ ℂ)
    (hb : ∀ k : ZMod N, stencilSymbol b (2 * π * k.val / N) ≠ 0) (n : ℕ) :
    ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (((stencilMatrix b N)⁻¹ * stencilMatrix a N) ^ n)‖ =
      ‖fun k : ZMod N =>
        stencilSymbol a (2 * π * k.val / N) / stencilSymbol b (2 * π * k.val / N)‖ ^ n := by
  simp_rw [stencilMatrix_eq_circulant, ← dft_mapDomain_neg_intCast] at hb ⊢
  exact norm_toEuclideanCLM_inv_circulant_mul_circulant_pow _ _ hb n

/-- The $`\mathcal{l}^2` operator norm of the {lean}`n`-th power of the stencil matrix of {lean}`a`
on {lean}`ZMod N` is the {lean}`n`-th power of the largest modulus of the symbol of {lean}`a` at the
grid frequencies $`2\pi \operatorname{val}(k) / N`. -/
theorem norm_toEuclideanCLM_stencilMatrix_pow (a : ℤ →₀ ℂ) (n : ℕ) :
    ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (stencilMatrix a N ^ n)‖ =
      ‖fun k : ZMod N => stencilSymbol a (2 * π * k.val / N)‖ ^ n := by
  simp_rw [stencilMatrix_eq_circulant, ← dft_mapDomain_neg_intCast]
  exact norm_toEuclideanCLM_circulant_pow _ n

end TauCeti
