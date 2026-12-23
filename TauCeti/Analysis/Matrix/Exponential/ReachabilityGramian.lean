/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Lyapunov.Basic
public import TauCeti.LinearAlgebra.Matrix.Control.Reachable
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.SpecialFunctions.Exponential.Vanishing
import TauCeti.LinearAlgebra.Matrix.Control.Observability
import TauCeti.MeasureTheory.Integral.PosSemidef
import scripts.DocRoles

set_option doc.verso true

/-!
# The reachability Gramian of a stable system

For a complex state matrix $`A` of type {forward_lean (ns := Matrix)}`Matrix n n ℂ` and an input
matrix $`B` of type {forward_lean (ns := Matrix)}`Matrix n m ℂ`, describing the continuous-time
system $`x' = A x + B u`, the _reachability Gramian_ is
$`P = \int_0^\infty \exp(tA) B B^{\mathsf{H}} \exp(tA^{\mathsf{H}}) \, dt`, the Lyapunov integral of
$`B B^{\mathsf{H}}`. When $`A` is stable, that is, every eigenvalue of $`A` has negative real part,
$`P` is positive semidefinite and is the unique solution of the Lyapunov equation
$`A P + P A^{\mathsf{H}} + B B^{\mathsf{H}} = 0`.

The quadratic form of $`P` at $`x` is the integral over $`t > 0` of the squared length of the row
vector $`x^{\mathsf{H}} \exp(tA) B`. So $`P x = 0` exactly when $`x^{\mathsf{H}} \exp(tA) B`
vanishes for every $`t > 0`, and by {name}`ContinuousLinearMap.forall_map_exp_smul_eq_zero_iff`
exactly when $`x^{\mathsf{H}} A^k B = 0` for every $`k`, that is, when $`x` is orthogonal to the
reachable subspace. Hence $`P` is positive definite if and only if $`(A, B)` is controllable.

## Main definitions

* {forward}`Matrix.reachabilityGramian` of $`A` and $`B`: the Lyapunov integral of
  $`B B^{\mathsf{H}}`.

## Main results

* {forward}`Matrix.reachabilityGramian_spec`: for stable $`A`, the Gramian is positive semidefinite
  and is the unique solution of $`A P + P A^{\mathsf{H}} + B B^{\mathsf{H}} = 0`.
* {forward}`Matrix.dotProduct_mulVec_reachabilityGramian`: for stable $`A`, the quadratic form of
  the Gramian at $`x` is the integral over $`(0, \infty)` of
  $`\lVert x^{\mathsf{H}} \exp(tA) B \rVert^2`.
* {forward}`Matrix.reachabilityGramian_mulVec_eq_zero_iff`: for stable $`A`, $`P x = 0` if and only
  if $`x^{\mathsf{H}} A^k B = 0` for every $`k`.
* {forward}`Matrix.posDef_reachabilityGramian_iff`: for stable $`A`, the Gramian is positive
  definite if and only if $`(A, B)` is controllable.

## References

* P. Benner, S. Gugercin, K. Willcox, *A survey of projection-based model reduction methods for
  parametric dynamical systems*, SIAM Review 57 (2015), 483–531: (3.10), p. 500, and (3.15),
  p. 501.
* Eduardo D. Sontag, _Mathematical Control Theory: Deterministic Finite Dimensional Systems_,
  second edition, Springer, 1998: Theorem 5, p. 109, for the finite-time Gramian, whose argument
  is followed here on the half-line.
-/

public section

open MeasureTheory NormedSpace Set
open scoped Matrix ComplexOrder

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The *reachability Gramian*
$`\int_0^\infty \exp(tA) B B^{\mathsf{H}} \exp(tA^{\mathsf{H}}) \, dt` of the pair $`(A, B)`, the
Lyapunov integral of {lean}`B * Bᴴ`. An entry whose integrand is not integrable on $`(0, \infty)` is
$`0`. -/
noncomputable def reachabilityGramian (A : Matrix n n ℂ) (B : Matrix n m ℂ) : Matrix n n ℂ :=
  lyapunovIntegral A (B * Bᴴ)

theorem reachabilityGramian_def (A : Matrix n n ℂ) (B : Matrix n m ℂ) :
    reachabilityGramian A B = lyapunovIntegral A (B * Bᴴ) :=
  (rfl)

/-- For stable {lean}`A` the reachability Gramian is positive semidefinite and is the unique
solution of the Lyapunov equation $`A P + P A^{\mathsf{H}} + B B^{\mathsf{H}} = 0`. -/
theorem reachabilityGramian_spec {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0)
    (B : Matrix n m ℂ) :
    (reachabilityGramian A B).PosSemidef ∧
      A * reachabilityGramian A B + reachabilityGramian A B * Aᴴ + B * Bᴴ = 0 ∧
      ∀ Y, A * Y + Y * Aᴴ + B * Bᴴ = 0 → Y = reachabilityGramian A B :=
  ⟨(posSemidef_self_mul_conjTranspose B).lyapunovIntegral hA,
    (lyapunovIntegral_spec hA _).2⟩

/-- The integrand of the reachability Gramian is $`G G^{\mathsf{H}}` with $`G = \exp(t(A)) \cdot B`,
so its quadratic form at {lean}`x` is $`v \cdot \operatorname{star}(v)` for the row vector
$`v = x^{\mathsf{H}} \exp(tA) B`. -/
private theorem dotProduct_mulVec_exp_smul_mul_mul_exp_smul (A : Matrix n n ℂ)
    (B : Matrix n m ℂ) (x : n → ℂ) (t : ℝ) :
    star x ⬝ᵥ ((exp ((t : ℂ) • A) * (B * Bᴴ) * exp ((t : ℂ) • Aᴴ)) *ᵥ x) =
      (star x ᵥ* (exp ((t : ℂ) • A) * B)) ⬝ᵥ star (star x ᵥ* (exp ((t : ℂ) • A) * B)) := by
  have hG : exp ((t : ℂ) • A) * (B * Bᴴ) * (exp ((t : ℂ) • A))ᴴ =
      exp ((t : ℂ) • A) * B * (exp ((t : ℂ) • A) * B)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [exp_smul_mul_mul_exp_smul_conjTranspose, hG, ← mulVec_mulVec, dotProduct_mulVec,
    star_vecMul, star_star]

/-- For stable {lean}`A`, the quadratic form of the reachability Gramian at {lean}`x` is the
integral over $`(0, \infty)` of the squared Euclidean length $`v \cdot \operatorname{star}(v)` of
the row vector $`v = x^{\mathsf{H}} \exp(tA) B`. -/
theorem dotProduct_mulVec_reachabilityGramian {A : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (B : Matrix n m ℂ) (x : n → ℂ) :
    star x ⬝ᵥ (reachabilityGramian A B *ᵥ x) = ∫ t in Ioi (0 : ℝ),
      (star x ᵥ* (exp ((t : ℂ) • A) * B)) ⬝ᵥ star (star x ᵥ* (exp ((t : ℂ) • A) * B)) := by
  rw [reachabilityGramian_def, lyapunovIntegral_def,
    TauCeti.dotProduct_mulVec_integral (lyapunovIntegral_spec hA _).1]
  simp only [dotProduct_mulVec_exp_smul_mul_mul_exp_smul]

open scoped Matrix.Norms.Operator in
/-- For stable {lean}`A`, the kernel of the reachability Gramian consists of the vectors {lean}`x`
orthogonal to every column of every $`A^k \cdot B`, that is, with $`x^{\mathsf{H}} A^k B = 0` for
all $`k`. -/
theorem reachabilityGramian_mulVec_eq_zero_iff {A : Matrix n n ℂ}
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (B : Matrix n m ℂ) (x : n → ℂ) :
    reachabilityGramian A B *ᵥ x = 0 ↔ ∀ k : ℕ, star x ᵥ* (A ^ k * B) = 0 := by
  -- The continuous linear functional `N ↦ xᴴ N B`, for the scoped operator norm, which makes the
  -- matrices a Banach algebra so that `t ↦ exp (t • A)` can be differentiated.
  let ℓ : Matrix n n ℂ →L[ℝ] (m → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun N ↦ star x ᵥ* (N * B)
      map_add' := fun N N' ↦ by rw [Matrix.add_mul, vecMul_add]
      map_smul' := fun c N ↦ by rw [Matrix.smul_mul, vecMul_smul, RingHom.id_apply] }
  have hℓ (t : ℝ) : star x ᵥ* (exp ((t : ℂ) • A) * B) = ℓ (exp (t • A)) := by
    simp only [ℓ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Complex.coe_smul]
  -- The quadratic form of the integrand is the real function `f t = ∑ᵢ ‖ℓ (exp (t • A)) i‖²`.
  have hsq (w : m → ℂ) : w ⬝ᵥ star w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, RCLike.mul_conj]
  have hzero (w : m → ℂ) : ∑ i, ‖w i‖ ^ 2 = 0 ↔ w = 0 := by
    rw [← Complex.ofReal_eq_zero, ← hsq, dotProduct_self_star_eq_zero]
  have hfc : Continuous fun t : ℝ ↦ ∑ i, ‖ℓ (exp (t • A)) i‖ ^ 2 := by
    have hc := ℓ.continuous.comp (differentiable_exp_smul_const ℝ A).continuous
    exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp hc).norm.pow 2
  have hfi : IntegrableOn (fun t : ℝ ↦ ∑ i, ‖ℓ (exp (t • A)) i‖ ^ 2) (Ioi 0) := by
    refine (TauCeti.integrable_dotProduct_mulVec (lyapunovIntegral_spec hA (B * Bᴴ)).1
      (star x) x).re.congr (ae_of_all _ fun t ↦ ?_)
    simp only [dotProduct_mulVec_exp_smul_mul_mul_exp_smul, hℓ, hsq, RCLike.re_to_complex,
      Complex.ofReal_re]
  have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by
    rw [closure_Ioi]
    exact mem_Ici.2 le_rfl
  rw [← (reachabilityGramian_spec hA B).1.dotProduct_mulVec_zero_iff,
    dotProduct_mulVec_reachabilityGramian hA]
  simp only [hℓ, hsq]
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun t ↦ by positivity) hfi]
  -- `xᴴ A ^ k B` is `ℓ (A ^ k)`, so the right side is the vanishing of `ℓ` along `exp (t • A)`.
  refine Iff.trans ?_ (ℓ.forall_map_exp_smul_eq_zero_iff isOpen_Ioi h0)
  refine ⟨fun h t ht ↦ (hzero _).1 ?_, fun h ↦ ?_⟩
  · exact Measure.eqOn_open_of_ae_eq h isOpen_Ioi hfc.continuousOn continuousOn_const ht
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ (hzero _).2 (h t ht))

/-- *The Gramian criterion for controllability.* For stable {lean}`A`, the reachability Gramian is
positive definite if and only if $`(A, B)` is controllable. -/
theorem posDef_reachabilityGramian_iff {A : Matrix n n ℂ} (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0)
    (B : Matrix n m ℂ) : (reachabilityGramian A B).PosDef ↔ IsControllable A B := by
  rw [(reachabilityGramian_spec hA B).1.posDef_iff_mulVec_injective,
    isControllable_iff_forall_vecMul_pow_mul_eq_zero]
  refine ⟨fun hinj w hw ↦ star_eq_zero.1 (hinj ?_), fun h x y hxy ↦ ?_⟩
  · rw [(reachabilityGramian_mulVec_eq_zero_iff hA B (star w)).2 (by simpa using hw),
      mulVec_zero]
  · rw [← sub_eq_zero, ← star_eq_zero]
    refine h _ ((reachabilityGramian_mulVec_eq_zero_iff hA B _).1 ?_)
    rw [mulVec_sub, hxy, sub_self]

end Matrix
