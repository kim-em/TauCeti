/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.LinearAlgebra.Complex.Module
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.LinearAlgebra.Complex.Conjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# Rotation speeds in finite-dimensional representations of $`\operatorname{so}(3)`

Let $`a_0, a_1, a_2` be elements of a real Lie algebra satisfying the cyclic relations
$`[a_0, a_1] = a_2`, $`[a_1, a_2] = a_0`, $`[a_2, a_0] = a_1` of the standard basis of
$`\operatorname{so}(3) \cong \mathfrak{su}(2)`
({name (scope := "TauCeti.Algebra.Lie.Orthogonal.CrossProduct.LieHom")}`TauCeti.soThreeLieHom`). In
a finite-dimensional real representation $`M`, the generator $`a_2` of the rotations about the third
axis can only rotate a plane at a half-integer speed: if $`[a_2, u] = c w` and $`[a_2, w] = -c u`
with $`u \ne 0`, then $`2 c` is an integer
({forward}`TauCeti.exists_int_two_mul_eq_of_lie_eq_smul`). For $`\operatorname{so}(3)` acting on
$`\mathbb{R}^3` the speeds are the integers $`0, 1`, and for
$`\mathfrak{su}(2) \cong \operatorname{so}(3)` acting on $`\mathbb{C}^2 = \mathbb{R}^4` they are
$`\pm 1/2`.

The reason is that the complexification of $`\operatorname{so}(3)` is
$`\mathfrak{sl}_2(\mathbb{C})`. In a complex Lie algebra the elements

$`h = 2 i a_2`, $`e = i a_0 - a_1`, $`f = i a_0 + a_1`

form an $`\mathfrak{sl}_2` triple as soon as $`a_2 \ne 0`
({forward}`TauCeti.isSl2Triple_two_mul_I_smul`). On $`\mathbb{C} \otimes M`, the vector
$`1 \otimes u + i \otimes w` is an eigenvector of $`h` with eigenvalue $`2 c`, and the eigenvalues
of the Cartan element of an $`\mathfrak{sl}_2` triple in a finite-dimensional module are integers
({name}`TauCeti.exists_int_of_lie_h_eq_smul`).

Applied to the adjoint representation of a compact Lie algebra, this is the integrality of the
Cartan integers of its real roots.

## Main results

* {forward}`TauCeti.isSl2Triple_two_mul_I_smul`: the complexified $`\operatorname{so}(3)` triple is
  an $`\mathfrak{sl}_2` triple.
* {forward}`TauCeti.exists_int_two_mul_eq_of_lie_eq_smul`: the rotation speeds of $`a_2` in a
  finite-dimensional real representation are half-integers.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter II, §5 (the representations of $`\operatorname{SU}(2)` and
  $`\operatorname{SO}(3)`) and Chapter V, §2.
-/

public section

open Complex TensorProduct

namespace TauCeti

/-- *The complexification of $`\operatorname{so}(3)` is $`\mathfrak{sl}_2(\mathbb{C})`.* If
$`a_0, a_1, a_2` in a complex Lie algebra satisfy the cyclic relations $`[a_0, a_1] = a_2`,
$`[a_1, a_2] = a_0`, $`[a_2, a_0] = a_1` of $`\operatorname{so}(3)` and $`a_2 \ne 0`, then
$`(2 i a_2, i a_0 - a_1, i a_0 + a_1)` is an $`\mathfrak{sl}_2` triple. -/
theorem isSl2Triple_two_mul_I_smul {L : Type*} [LieRing L] [LieAlgebra ℂ L] {a : Fin 3 → L}
    (h₀ : ⁅a 0, a 1⁆ = a 2) (h₁ : ⁅a 1, a 2⁆ = a 0) (h₂ : ⁅a 2, a 0⁆ = a 1) (ha : a 2 ≠ 0) :
    IsSl2Triple ((2 * I) • a 2) (I • a 0 - a 1) (I • a 0 + a 1) where
  h_ne_zero := smul_ne_zero (by simp) ha
  lie_e_f := by
    have h₀' : ⁅a 1, a 0⁆ = -a 2 := by rw [← lie_skew, h₀]
    simp only [sub_lie, lie_add, smul_lie, lie_smul, lie_self, h₀, h₀', smul_zero]
    module
  lie_h_e_nsmul := by
    have h₁' : ⁅a 2, a 1⁆ = -a 0 := by rw [← lie_skew, h₁]
    simp only [lie_sub, smul_lie, lie_smul, h₂, h₁', smul_smul]
    match_scalars
    · linear_combination 2 * I_sq
    · ring
  lie_h_f_nsmul := by
    have h₁' : ⁅a 2, a 1⁆ = -a 0 := by rw [← lie_skew, h₁]
    simp only [lie_add, smul_lie, lie_smul, h₂, h₁', smul_smul]
    match_scalars
    · linear_combination 2 * I_sq
    · ring

/-- *Rotation speeds in representations of $`\operatorname{so}(3)` are half-integers.* Let
$`a_0, a_1, a_2` in a real Lie algebra {lean}`L` satisfy the cyclic relations $`[a_0, a_1] = a_2`,
$`[a_1, a_2] = a_0`, $`[a_2, a_0] = a_1` of $`\operatorname{so}(3)`, and let {lean}`M` be a
finite-dimensional {lean}`L`-module. If $`a_2` rotates a pair $`u \ne 0, w` at speed {lean}`c`,
$`[a_2, u] = c w` and $`[a_2, w] = -c u`, then $`2 c` is an integer. -/
theorem exists_int_two_mul_eq_of_lie_eq_smul {L M : Type*} [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup M] [Module ℝ M] [LieRingModule L M] [LieModule ℝ L M] [Module.Finite ℝ M]
    {a : Fin 3 → L} (h₀ : ⁅a 0, a 1⁆ = a 2) (h₁ : ⁅a 1, a 2⁆ = a 0) (h₂ : ⁅a 2, a 0⁆ = a 1)
    {u w : M} {c : ℝ} (hu : ⁅a 2, u⁆ = c • w) (hw : ⁅a 2, w⁆ = -(c • u)) (hu0 : u ≠ 0) :
    ∃ n : ℤ, 2 * c = n := by
  -- Pass to the complexifications `ℂ ⊗ L` and `ℂ ⊗ M`.
  let A : Fin 3 → ℂ ⊗[ℝ] L := fun i ↦ (1 : ℂ) ⊗ₜ a i
  have hA (i j : Fin 3) : ⁅A i, A j⁆ = (1 : ℂ) ⊗ₜ ⁅a i, a j⁆ := by
    simp [A, LieAlgebra.ExtendScalars.bracket_tmul]
  let U : ℂ ⊗[ℝ] M := (1 : ℂ) ⊗ₜ u
  let W : ℂ ⊗[ℝ] M := (1 : ℂ) ⊗ₜ w
  let T := LieModule.toEnd ℂ (ℂ ⊗[ℝ] L) (ℂ ⊗[ℝ] M)
  have hU : T (A 2) U = (c : ℂ) • W := by
    simp [T, A, U, W, hu, tmul_smul, ← algebraMap_smul ℂ c]
  have hW : T (A 2) W = -((c : ℂ) • U) := by
    simp [T, A, U, W, hw, tmul_neg, tmul_smul, ← algebraMap_smul ℂ c]
  -- The vector `1 ⊗ u + i ⊗ w` is an eigenvector of `h = 2 i a₂` with eigenvalue `2 c`.
  have hlie : T ((2 * I) • A 2) (U + I • W) = ((2 * c : ℝ) : ℂ) • (U + I • W) := by
    simp only [map_smul, map_add, LinearMap.smul_apply, hU, hW, smul_add, smul_neg, smul_smul]
    match_scalars
    · ring
    · linear_combination (-2 * (c : ℂ)) * I_sq
  -- It is nonzero, since its real part is `u`.
  have hm0 : U + I • W ≠ 0 := by
    intro h
    have := congrArg (realPart M) h
    simp [U, W, smul_tmul', hu0] at this
  by_cases hh : (2 * I) • A 2 = 0
  · -- If `a₂` acts by zero on the complexification, the speed `c` vanishes.
    refine ⟨0, ?_⟩
    rw [hh, map_zero, LinearMap.zero_apply] at hlie
    have := (smul_eq_zero.mp hlie.symm).resolve_right hm0
    exact_mod_cast this
  · have hA2 : A 2 ≠ 0 := fun h ↦ hh (by rw [h, smul_zero])
    rw [LieModule.toEnd_apply_apply] at hlie
    obtain ⟨n, hn⟩ := exists_int_of_lie_h_eq_smul
      (isSl2Triple_two_mul_I_smul (by rw [hA, h₀]) (by rw [hA, h₁]) (by rw [hA, h₂]) hA2) hlie hm0
    exact ⟨n, by exact_mod_cast hn⟩

end TauCeti
