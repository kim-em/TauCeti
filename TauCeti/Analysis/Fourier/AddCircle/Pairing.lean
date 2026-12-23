/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairings of trigonometric polynomials

A pairing $`B` of two vector-valued trigonometric polynomials on $`\operatorname{AddCircle}(T)`,
which is linear in its second argument and semilinear in its first along a ring homomorphism
$`\sigma \colon \mathbb{C} \to \mathbb{C}`, is again a trigonometric polynomial,
provided $`\sigma` sends each Fourier monomial {forward_lean}`fourier m` to a monomial
$`\operatorname{fourier}(\varphi(m))`. The frequencies of the pairing are then the sums
$`\varphi m + n` ({forward}`LinearMap.apply_sum_fourier_smul`, and
{forward}`ContinuousLinearMap.apply_sum_fourier_smul` for continuous pairings). For a bilinear
pairing $`\varphi` is the identity; for a sesquilinear pairing, such as an inner product, $`\sigma`
is complex conjugation and $`\varphi` is negation.
-/

public section

variable {T : ℝ} {X Y Z : Type*} {σ : ℂ →+* ℂ}

namespace LinearMap

variable [AddCommMonoid X] [Module ℂ X] [AddCommMonoid Y] [Module ℂ Y] [AddCommMonoid Z]
  [Module ℂ Z]

/-- A pairing {lean}`B`, semilinear in its first argument along {lean}`σ`, of two trigonometric
polynomials $`\sum a(m) e_m` and $`\sum b(n) e_n` is the double sum
$`\sum e_{\varphi m + n} B(a(m), b(n))`, when {lean}`σ` sends each monomial $`e_m` to
$`e_{\varphi m}`. -/
theorem apply_sum_fourier_smul {φ : ℤ → ℤ}
    (hφ : ∀ m (x : AddCircle T), σ (AddCircle.fourier m x) = AddCircle.fourier (φ m) x)
    (B : X →ₛₗ[σ] Y →ₗ[ℂ] Z) (s t : Finset ℤ) (a : ℤ → X) (b : ℤ → Y) (x : AddCircle T) :
    B (∑ m ∈ s, AddCircle.fourier m x • a m) (∑ n ∈ t, AddCircle.fourier n x • b n) =
      ∑ m ∈ s, ∑ n ∈ t, AddCircle.fourier (φ m + n) x • B (a m) (b n) := by
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, RingHom.id_apply, hφ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [AddCircle.fourier_add, mul_comm]

end LinearMap

namespace ContinuousLinearMap

variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A continuous pairing {lean}`B`, semilinear in its first argument along {lean}`σ`, of two
trigonometric polynomials $`\sum a(m) e_m` and $`\sum b(n) e_n` is the double sum
$`\sum e_{\varphi m + n} B(a(m), b(n))`, when {lean}`σ` sends each monomial $`e_m` to
$`e_{\varphi m}`. -/
theorem apply_sum_fourier_smul {φ : ℤ → ℤ}
    (hφ : ∀ m (x : AddCircle T), σ (AddCircle.fourier m x) = AddCircle.fourier (φ m) x)
    (B : X →SL[σ] Y →L[ℂ] Z) (s t : Finset ℤ) (a : ℤ → X) (b : ℤ → Y) (x : AddCircle T) :
    B (∑ m ∈ s, AddCircle.fourier m x • a m) (∑ n ∈ t, AddCircle.fourier n x • b n) =
      ∑ m ∈ s, ∑ n ∈ t, AddCircle.fourier (φ m + n) x • B (a m) (b n) :=
  B.toLinearMap₁₂.apply_sum_fourier_smul hφ s t a b x

end ContinuousLinearMap
