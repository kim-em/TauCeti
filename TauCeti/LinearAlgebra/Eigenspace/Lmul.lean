/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenvalues of left multiplication

For a finite-dimensional algebra $`A` over a field $`K`, the eigenvalues of left multiplication by
$`x` are exactly the spectrum of $`x` ({forward}`Algebra.hasEigenvalue_lmul_iff_mem_spectrum`). In a
nontrivial algebra without zero divisors over a commutative ring, of any dimension, the eigenvalues
of left multiplication by $`x` are precisely the scalars $`\mu` with
{forward_lean}`algebraMap μ = x` ({forward}`Algebra.hasEigenvalue_lmul_iff_eq_algebraMap`). So there
is one only when $`x` is in the image of the algebra map, and it is unique when that map is
injective, e.g. over a field.
-/

public section

namespace Algebra

/-- In a finite-dimensional algebra {lean}`A` over a field {lean}`K`, left multiplication by
{lean}`x` has eigenvalue {lean}`μ` exactly when {lean}`μ` belongs to the spectrum of {lean}`x` in
{lean}`A`. -/
theorem hasEigenvalue_lmul_iff_mem_spectrum {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] {x : A} {μ : K} :
    (Algebra.lmul K A x).HasEigenvalue μ ↔ μ ∈ spectrum K x := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum]
  simp only [spectrum.mem_iff, ← (Algebra.lmul K A).commutes, ← map_sub, Algebra.lmul_isUnit_iff]

/-- In a nontrivial algebra {lean}`A` without zero divisors over a commutative ring {lean}`K`, left
multiplication by {lean}`x` has eigenvalue {lean}`μ` exactly when {lean}`x` is the image of
{lean}`μ` under the algebra map. No finiteness of {lean}`A` is needed. -/
theorem hasEigenvalue_lmul_iff_eq_algebraMap {K A : Type*} [CommRing K] [Ring A] [NoZeroDivisors A]
    [Nontrivial A] [Algebra K A] {x : A} {μ : K} :
    (Algebra.lmul K A x).HasEigenvalue μ ↔ x = algebraMap K A μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (by simp [h, Algebra.smul_def]), one_ne_zero⟩⟩
  -- An eigenvector `v ≠ 0` satisfies `x * v = μ * v`, and `v` can be cancelled.
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  exact mul_right_cancel₀ hv.2 (by simpa [Algebra.smul_def] using hv.apply_eq_smul)

end Algebra
