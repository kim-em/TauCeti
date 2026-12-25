/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Endomorphisms annihilated by a split quadratic

In an algebra $`A` over a commutative ring $`R`, the product
$`(a - \rho_1 \cdot 1) \cdot (a - \rho_2 \cdot 1)` expands to
$`a \cdot a - (\rho_1 + \rho_2) \cdot a + (\rho_1 \cdot \rho_2) \cdot 1`, so it vanishes exactly
when $`a \cdot a = (\rho_1 + \rho_2) \cdot a - (\rho_1 \cdot \rho_2) \cdot 1`.

An endomorphism $`f` of an $`R`-module with $`(f - \rho_1 \cdot 1) \cdot (f - \rho_2 \cdot 1) = 0`
has $`\rho_1` as an eigenvalue unless $`f = \rho_2 \cdot 1`: otherwise $`f - \rho_1 \cdot 1` would
be injective and force $`f - \rho_2 \cdot 1 = 0`. Over a domain, acting on a torsion-free module,
every eigenvalue of such an $`f` is $`\rho_1` or $`\rho_2`. So when $`f` is neither
$`\rho_1 \cdot 1` nor $`\rho_2 \cdot 1`, its eigenvalues are exactly $`\rho_1` and $`\rho_2`.

## Main results

* {forward}`TauCeti.sub_smul_one_mul_sub_smul_one`: the expansion of
  $`(a - \rho_1 \cdot 1) \cdot (a - \rho_2 \cdot 1)`.
* {forward}`TauCeti.sub_smul_one_mul_sub_smul_one_eq_smul_add`: changing the first root,
  $`(a - t \cdot 1) \cdot (a - d \cdot 1) = (c - t) \cdot (a - d \cdot 1) + (a - c \cdot 1) \cdot (a - d \cdot 1)`.
* {forward}`TauCeti.sub_smul_one_mul_sub_smul_one_eq_zero_iff`:
  $`(a - \rho_1 \cdot 1) \cdot (a - \rho_2 \cdot 1) = 0` exactly when
  $`a \cdot a = (\rho_1 + \rho_2) \cdot a - (\rho_1 \cdot \rho_2) \cdot 1`.
* {forward}`Module.End.hasEigenvalue_of_sub_smul_one_mul_eq_zero`: $`\rho_1` is an eigenvalue of
  $`f` when $`(f - \rho_1 \cdot 1) \cdot (f - \rho_2 \cdot 1) = 0` and $`f \ne \rho_2 \cdot 1`.
* {forward}`Module.End.HasEigenvalue.eq_or_eq_of_sub_smul_one_mul_eq_zero`: over a domain, every
  eigenvalue of such an $`f` is $`\rho_1` or $`\rho_2`.
* {forward}`Module.End.hasEigenvalue_iff_of_sub_smul_one_mul_eq_zero`: if moreover $`f` is neither
  $`\rho_1 \cdot 1` nor $`\rho_2 \cdot 1`, its eigenvalues are exactly $`\rho_1` and $`\rho_2`.
-/

public section

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Expansion of $`(a - \rho_1 \cdot 1) \cdot (a - \rho_2 \cdot 1)` in an {lean}`R`-algebra. -/
theorem sub_smul_one_mul_sub_smul_one (a : A) (ρ₁ ρ₂ : R) :
    (a - ρ₁ • 1) * (a - ρ₂ • 1) = a * a - (ρ₁ + ρ₂) • a + (ρ₁ * ρ₂) • 1 := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- Changing the first root of $`(a - t \cdot 1) \cdot (a - d \cdot 1)` to {lean}`c` in an
{lean}`R`-algebra costs the multiple $`(c - t) \cdot (a - d \cdot 1)`. -/
theorem sub_smul_one_mul_sub_smul_one_eq_smul_add (a : A) (c d t : R) :
    (a - t • 1) * (a - d • 1) = (c - t) • (a - d • 1) + (a - c • 1) * (a - d • 1) := by
  simp only [sub_mul, smul_mul_assoc, one_mul]
  module

/-- An element {lean}`a` of an {lean}`R`-algebra is annihilated by
$`(a - \rho_1 \cdot 1) \cdot (a - \rho_2 \cdot 1)` exactly when
$`a \cdot a = (\rho_1 + \rho_2) \cdot a - (\rho_1 \cdot \rho_2) \cdot 1`. -/
theorem sub_smul_one_mul_sub_smul_one_eq_zero_iff {a : A} {ρ₁ ρ₂ : R} :
    (a - ρ₁ • 1) * (a - ρ₂ • 1) = 0 ↔ a * a = (ρ₁ + ρ₂) • a - (ρ₁ * ρ₂) • 1 := by
  rw [sub_smul_one_mul_sub_smul_one, sub_add, sub_eq_zero]

end TauCeti

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {f : End R M} {ρ₁ ρ₂ : R}

/-- If $`(f - \rho_1 \cdot 1) \cdot (f - \rho_2 \cdot 1) = 0` and $`f \ne \rho_2 \cdot 1`, then
{lean}`ρ₁` is an eigenvalue of {lean}`f`. -/
theorem hasEigenvalue_of_sub_smul_one_mul_eq_zero (h : (f - ρ₁ • 1) * (f - ρ₂ • 1) = 0)
    (hf : f ≠ ρ₂ • 1) : f.HasEigenvalue ρ₁ := by
  rw [hasEigenvalue_iff, eigenspace_def, Ne, LinearMap.ker_eq_bot]
  refine fun hinj ↦ hf (sub_eq_zero.mp (LinearMap.ext fun x ↦ hinj ?_))
  rw [← mul_apply_eq_comp, h, LinearMap.zero_apply, map_zero]

/-- Over a domain, every eigenvalue of an endomorphism {lean}`f` of a torsion-free module with
$`(f - \rho_1 \cdot 1) \cdot (f - \rho_2 \cdot 1) = 0` is {lean}`ρ₁` or {lean}`ρ₂`. -/
theorem HasEigenvalue.eq_or_eq_of_sub_smul_one_mul_eq_zero [IsDomain R] [IsTorsionFree R M]
    {θ : R} (hθ : f.HasEigenvalue θ) (h : (f - ρ₁ • 1) * (f - ρ₂ • 1) = 0) :
    θ = ρ₁ ∨ θ = ρ₂ := by
  obtain ⟨x, hx⟩ := hθ.exists_hasEigenvector
  have hsub (ρ : R) : (f - ρ • 1) x = (θ - ρ) • x := by
    simp [hx.apply_eq_smul, sub_smul]
  have hzero := congr($h x)
  rw [mul_apply_eq_comp, hsub, map_smul, hsub, smul_smul, LinearMap.zero_apply,
    smul_eq_zero_iff_left hx.2, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hzero
  exact hzero.symm

/-- Over a domain, the eigenvalues of an endomorphism {lean}`f` of a torsion-free module with
$`(f - \rho_1 \cdot 1) \cdot (f - \rho_2 \cdot 1) = 0` are exactly {lean}`ρ₁` and {lean}`ρ₂`,
provided {lean}`f` is neither $`\rho_1 \cdot 1` nor $`\rho_2 \cdot 1`. -/
theorem hasEigenvalue_iff_of_sub_smul_one_mul_eq_zero [IsDomain R] [IsTorsionFree R M]
    (h : (f - ρ₁ • 1) * (f - ρ₂ • 1) = 0) (h₁ : f ≠ ρ₁ • 1) (h₂ : f ≠ ρ₂ • 1) {θ : R} :
    f.HasEigenvalue θ ↔ θ = ρ₁ ∨ θ = ρ₂ := by
  refine ⟨fun hθ ↦ hθ.eq_or_eq_of_sub_smul_one_mul_eq_zero h, ?_⟩
  rintro (rfl | rfl)
  · exact hasEigenvalue_of_sub_smul_one_mul_eq_zero h h₂
  · refine hasEigenvalue_of_sub_smul_one_mul_eq_zero ?_ h₁
    rw [TauCeti.sub_smul_one_mul_sub_smul_one, add_comm _ ρ₁, mul_comm _ ρ₁,
      ← TauCeti.sub_smul_one_mul_sub_smul_one, h]

end Module.End
