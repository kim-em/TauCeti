/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.LeftMulMatrixRpow
public import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Adjoint
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Complexification
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.CliffordGroup
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Real powers of positive Spin elements

Let $`Q` be a nondegenerate quadratic form on a finite-dimensional space over
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, and fix a basis $`B` of its Clifford algebra. For a
Clifford element $`a` whose left multiplication matrix $`M` is positive semidefinite, the real power
{name}`Algebra.leftMulMatrixRpow` applied to $`B`, $`a` and $`t` is the Clifford element with matrix
$`M^t`. If $`a` lies in the Spin group, then so does every real power $`a^t`.

The Spin group consists of the even elements $`x` with {forward_lean}`star x * x = 1`,
{forward_lean}`x * star x = 1` and
$`\operatorname{involute}(x) \cdot v \cdot \operatorname{star}(x)` a vector for every vector $`v`.
The real power of an even element is even, being a polynomial in it. The other conditions are
bilinear identities $`\Phi (x, x) = d`, since {name}`star` is linear. The natural powers $`a^n` are
Spin elements, so they satisfy these identities, and
{name}`Algebra.bilin_leftMulMatrixRpow_eq_of_forall_pow` extends the identities to all real powers.

For a real form $`Q` with a real orthonormal basis, the ordered-product basis $`e_s` of the
complexified Clifford algebra $`C\ell(\mathbb{C} \otimes V, Q_{\mathbb{C}})` is orthonormal for the
positive-form trace pairing. For a Spin element $`g`, the matrix of $`g^\dagger * g` is positive
definite, where $`g^\dagger = \operatorname{complexConj}(\operatorname{reverse}(g))` is the
positive-form adjoint
({name}`CliffordAlgebra.posDef_toMatrix_mulLeft_complexConj_reverse_mul_self`). Also,
$`g^\dagger * g` is again a Spin element
({name}`CliffordAlgebra.complexConj_reverse_mem_spinGroup`). So all the real powers
$`(g^\dagger g)^t` lie in the Spin group. They are the positive factors of the polar decomposition
$`g = (g (g^\dagger g)^{-1/2}) (g^\dagger g)^{1/2}` of complex Spin elements.

## Main results

* {forward}`CliffordAlgebra.leftMulMatrixRpow_mem_spinGroup`: for a nondegenerate form, the real
  powers of a Spin element with positive semidefinite matrix are Spin elements.
* {forward}`CliffordAlgebra.leftMulMatrixRpow_complexConj_reverse_mul_self_mem_spinGroup`: for a
  real orthonormal basis, the real powers of $`g^\dagger * g` are Spin elements for every Spin
  element $`g`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §2 and §5.
-/

public section

open scoped MatrixOrder ComplexOrder

namespace CliffordAlgebra

/-- *Real powers of positive Spin elements are Spin elements.* Let {lean}`Q` be a nondegenerate
quadratic form on a finite-dimensional space over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, and
{lean}`B` a basis of its Clifford algebra. If {lean}`a` lies in the Spin group and its left
multiplication matrix is positive semidefinite, then every real power
{lean}`Algebra.leftMulMatrixRpow B a t` lies in the Spin group. -/
theorem leftMulMatrixRpow_mem_spinGroup {𝕜 W J : Type*} [RCLike 𝕜] [AddCommGroup W] [Module 𝕜 W]
    [FiniteDimensional 𝕜 W] [Fintype J] [DecidableEq J] {Q : QuadraticForm 𝕜 W}
    (hQ : Q.Nondegenerate) (B : Module.Basis J 𝕜 (CliffordAlgebra Q)) {a : CliffordAlgebra Q}
    (ha : a ∈ spinGroup Q) (hM : 0 ≤ Algebra.leftMulMatrix B a) (t : ℝ) :
    Algebra.leftMulMatrixRpow B a t ∈ spinGroup Q := by
  rcases subsingleton_or_nontrivial W with hW | hW
  · -- On the zero space the Lipschitz group is trivial, so `a = 1` and its real powers are `1`.
    obtain ⟨u, hu, rfl⟩ := pinGroup.mem_lipschitzGroup (spinGroup.mem_pin ha)
    simp only [SetLike.mem_coe, Subgroup.mem_toSubmonoid, lipschitzGroup_eq_bot,
      Subgroup.mem_bot] at hu
    subst hu
    rw [Units.coeHom_apply, Units.val_one,
      (Algebra.leftMulMatrixRpow_eq_iff B (y := 1)).2 (by simp)]
    exact one_mem _
  have hspin (x : CliffordAlgebra Q) :=
    mem_spinGroup_iff_unitary_even_and_involute_act_ι_mem_range_ι (x := x) Q hQ hQ.exists_isUnit
  have hpow (n : ℕ) := (hspin _).1 (pow_mem ha n)
  -- The real power is a polynomial in the even element `a`, so it is even.
  have heven : Algebra.leftMulMatrixRpow B a t ∈ even Q :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (by simpa using (hpow 1).2.1))
      (Algebra.leftMulMatrixRpow_mem_adjoin B a t)
  -- The other conditions are bilinear identities, since `star = reverse ∘ involute` is linear.
  let starL : CliffordAlgebra Q →ₗ[𝕜] CliffordAlgebra Q := reverse ∘ₗ involute.toLinearMap
  have hstarL (x : CliffordAlgebra Q) : starL x = star x := (star_def x).symm
  rw [hspin, Unitary.mem_iff]
  refine ⟨⟨?_, ?_⟩, heven, fun m ↦ ?_⟩
  · simpa [hstarL] using Algebra.bilin_leftMulMatrixRpow_eq_of_forall_pow hM
      ((LinearMap.mul 𝕜 _).compl₁₂ starL LinearMap.id) 1
      (fun n ↦ by simpa [hstarL] using (Unitary.mem_iff.1 (hpow n).1).1) t
  · simpa [hstarL] using Algebra.bilin_leftMulMatrixRpow_eq_of_forall_pow hM
      ((LinearMap.mul 𝕜 _).compl₁₂ LinearMap.id starL) 1
      (fun n ↦ by simpa [hstarL] using (Unitary.mem_iff.1 (hpow n).1).2) t
  · -- Twisted conjugation by an even element is ordinary conjugation; read it modulo vectors.
    have key := Algebra.bilin_leftMulMatrixRpow_eq_of_forall_pow hM
      (((LinearMap.mul 𝕜 _).compl₁₂ (LinearMap.mulRight 𝕜 (ι Q m)) starL).compr₂
        (LinearMap.range (ι Q)).mkQ) 0
      (fun n ↦ by
        have hn := (hpow n).2.2 m
        rw [involute_eq_of_mem_even (hpow n).2.1] at hn
        simpa [hstarL, Submodule.Quotient.mk_eq_zero] using hn) t
    rw [involute_eq_of_mem_even heven]
    simpa [hstarL, Submodule.Quotient.mk_eq_zero] using key

/-- *The real powers of $`g^\dagger g` are Spin elements.* Let {lean}`Q` be a real quadratic form
with a real orthonormal basis {lean}`b`, and $`e_s` the ordered-product basis of
$`C\ell(\mathbb{C} \otimes V, Q_{\mathbb{C}})` for $`1 \otimes b`. For every Spin element {lean}`g`
of $`Q_{\mathbb{C}}`, every real power $`(g^\dagger g)^t`, taken through the matrix of
$`g^\dagger * g` in the basis $`e_s`, lies in the Spin group. Here
$`g^\dagger = \operatorname{complexConj}(\operatorname{reverse}(g))` is the positive-form adjoint,
and the matrix of $`g^\dagger * g` is positive definite. -/
theorem leftMulMatrixRpow_complexConj_reverse_mul_self_mem_spinGroup {V I : Type*}
    [AddCommGroup V] [Module ℝ V] [LinearOrder I] [Fintype I] {Q : QuadraticForm ℝ V}
    {b : Module.Basis I ℝ V} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    (hQ : ∀ i, Q (b i) = 1) (g : spinGroup (Q.baseChange ℂ)) (t : ℝ) :
    Algebra.leftMulMatrixRpow (basis (Q.baseChange ℂ) (b.baseChange ℂ))
        (complexConj Q (reverse (g : CliffordAlgebra (Q.baseChange ℂ))) * g) t ∈
      spinGroup (Q.baseChange ℂ) := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have hM := (posDef_toMatrix_mulLeft_complexConj_reverse_mul_self hb hQ
    (spinGroup.isUnit_coe g)).posSemidef.nonneg
  rw [Algebra.toMatrix_lmul_eq] at hM
  exact leftMulMatrixRpow_mem_spinGroup
    (QuadraticForm.Nondegenerate.baseChange (QuadraticMap.nondegenerate_of_isOrthoᵢ hb
      (by simp [hQ])))
    _ (mul_mem (complexConj_reverse_mem_spinGroup g.property) g.property) hM t

end CliffordAlgebra
