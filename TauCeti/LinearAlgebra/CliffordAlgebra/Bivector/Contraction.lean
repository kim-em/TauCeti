/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Square
import scripts.DocRoles

set_option doc.verso true

/-!
# The commutator of a Clifford two-vector with a generator

Write $`c =` {name}`CliffordAlgebra.ι` $`Q` and $`c_2 =` {name}`CliffordAlgebra.bivectorExterior`
$`Q` for Clifford multiplication by vectors and by two-forms, over a commutative ring in which $`2`
is invertible. The commutator of $`c_2(F)` with a generator is the Clifford image of the contraction
of $`F` by the polar form of $`Q`: $`[c_2(F), c(v)] = -c(Q(v, \cdot) \lrcorner F)`.

For a real inner product space $`V` and the quadratic form $`Q(v) = -\|v\|^2`, the polar form is
$`-2 \langle v, \cdot \rangle`, so $`[c_2(F), c(v)] = 2\, c(v \lrcorner F)` with $`v \lrcorner F`
the contraction {name}`TauCeti.twoVectorContraction` applied to $`F` and $`v`. So $`c_2(F)` acts on
the generators by twice the skew endomorphism of $`F`. In the other direction, a skew endomorphism
$`A` gives the Clifford element $`\sum_k c(e_k)\, c(A(e_k))` for an orthonormal basis $`(e_k)`, and
it acts on the generators by $`4A`.

## Main results

* {forward}`TauCeti.bivectorExterior_lie_ι`: $`[c_2(F), c(v)] = -c(Q(v, \cdot) \lrcorner F)`.
* {forward}`TauCeti.bivectorExterior_lie_ι_of_eq_neg_norm_sq`: for $`Q(v) = -\|v\|^2`,
  $`[c_2(F), c(v)] = 2\, c(v \lrcorner F)`.
* {forward}`TauCeti.sum_ι_mul_ι_lie_ι`: for $`Q(v) = -\|v\|^2` and a skew endomorphism $`A`,
  $`[\sum_k c(e_k)\, c(A(e_k)), c(v)] = 4\, c(A(v))`.
-/

public section

namespace TauCeti

open CliffordAlgebra exteriorPower
open scoped RealInnerProductSpace

/-- *The commutator of a Clifford two-vector with a generator*: over a commutative ring in which
$`2` is invertible, $`[c_2(F), c(v)] = -c(Q(v, \cdot) \lrcorner F)`, the contraction of {lean}`F` by
the polar form of {lean}`Q` at {lean}`v`, read as a vector with {name}`ExteriorAlgebra.ιInv`. -/
theorem bivectorExterior_lie_ι {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M]
    [Module R M] {Q : QuadraticForm R M} (F : ⋀[R]^2 M) (v : M) :
    ⁅bivectorExterior Q F, ι Q v⁆ = -ι Q (ExteriorAlgebra.ιInv
      (contractLeft (QuadraticMap.polarBilin Q v) (F : ExteriorAlgebra R M))) := by
  -- Both sides are linear in `F`; compare them on `a ∧ b`.
  have key : (LinearMap.mulRight R (ι Q v) - LinearMap.mulLeft R (ι Q v)) ∘ₗ bivectorExterior Q =
      -(ι Q ∘ₗ ExteriorAlgebra.ιInv ∘ₗ contractLeft (QuadraticMap.polarBilin Q v) ∘ₗ
        (⋀[R]^2 M).subtype) :=
    linearMap_ext_ιMulti_two fun a b ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
        LinearMap.mulRight_apply, LinearMap.mulLeft_apply, LinearMap.neg_apply,
        Submodule.subtype_apply, ιMulti_apply_coe, ExteriorAlgebra.contractLeft_ιMulti]
      rw [bivectorExterior_apply_ιMulti, ← Ring.lie_def, bivector_lie_ι]
      simp [Fin.sum_univ_two, Fin.removeNth, ExteriorAlgebra.ιMulti_apply, sub_eq_add_neg,
        QuadraticMap.polar_comm Q v, ExteriorAlgebra.ι_leftInverse _]
  simpa [Ring.lie_def] using LinearMap.congr_fun key F

/-- *The Clifford image of a two-vector generates its contraction*: for $`Q(v) = -\|v\|^2`,
$`[c_2(F), c(v)] = 2\, c(v \lrcorner F)`, where $`v \lrcorner F` is
{lean}`TauCeti.twoVectorContraction F v`. -/
theorem bivectorExterior_lie_ι_of_eq_neg_norm_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {Q : QuadraticForm ℝ V} (hQ : ∀ v, Q v = -‖v‖ ^ 2) (F : ⋀[ℝ]^2 V)
    (v : V) : ⁅bivectorExterior Q F, ι Q v⁆ = ι Q ((2 : ℝ) • twoVectorContraction F v) := by
  have hpolar : QuadraticMap.polarBilin Q v = (-2 : ℝ) • innerₗ V v :=
    LinearMap.ext fun w ↦ by simp [QuadraticMap.polar_eq_neg_two_inner hQ]
  rw [bivectorExterior_lie_ι, hpolar, map_smul, LinearMap.smul_apply, map_smul, map_smul,
    twoVectorContraction_apply, map_smul]
  module

/-- *The Clifford element of a skew endomorphism generates it*: for $`Q(v) = -\|v\|^2`, an
orthonormal basis $`(e_k)` and a skew endomorphism {lean}`A`, {lean}`∀ p q, ⟪A p, q⟫ = -⟪p, A q⟫`,
the Clifford element $`\sum_k c(e_k)\, c(A(e_k))` acts on generators by
$`[\sum_k c(e_k)\, c(A(e_k)), c(v)] = 4\, c(A(v))`. -/
theorem sum_ι_mul_ι_lie_ι {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : QuadraticForm ℝ V} (hQ : ∀ v, Q v = -‖v‖ ^ 2) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ V) {A : V →ₗ[ℝ] V} (hA : ∀ p q, ⟪A p, q⟫ = -⟪p, A q⟫) (v : V) :
    ⁅∑ k, ι Q (b k) * ι Q (A (b k)), ι Q v⁆ = ι Q ((4 : ℝ) • A v) := by
  have hpolar := QuadraticMap.polar_eq_neg_two_inner hQ
  have h₁ : ∑ k, QuadraticMap.polar Q (A (b k)) v • b k = (2 : ℝ) • A v := by
    simp_rw [hpolar, hA, mul_neg, neg_mul, neg_neg, mul_smul, ← Finset.smul_sum, b.sum_repr']
  have h₂ : ∑ k, QuadraticMap.polar Q (b k) v • A (b k) = (-2 : ℝ) • A v := by
    have h := congrArg A (b.sum_repr' v)
    simp_rw [map_sum, map_smul] at h
    simp_rw [hpolar, mul_smul, ← Finset.smul_sum]
    exact congrArg _ h
  have hlie (u w : V) : ι Q u * ι Q w * ι Q v - ι Q v * (ι Q u * ι Q w) =
      ι Q (QuadraticMap.polar Q w v • u - QuadraticMap.polar Q u v • w) := by
    rw [← Ring.lie_def, ι_mul_ι_lie_ι]
  rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [hlie]
  rw [← map_sum, Finset.sum_sub_distrib, h₁, h₂, ← sub_smul]
  norm_num

end TauCeti
