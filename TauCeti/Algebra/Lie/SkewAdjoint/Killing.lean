/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.SkewAdjoint
import TauCeti.Algebra.Lie.GeneralLinear.Killing
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.LinearAlgebra.Matrix.SkewAdjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The Killing form of a skew-adjoint matrix Lie algebra

Let $`J` be an invertible $`n \times n` matrix over a field $`K` of characteristic other than two
with $`J^T = \varepsilon \cdot J`. The orthogonal Lie algebras are the case $`\varepsilon = 1` and
the symplectic Lie algebra is the case $`\varepsilon = -1`. On the Lie algebra
$`\operatorname{skewAdjointMatricesLieSubalgebra}(J)` of the matrices $`A` with $`A^T J = -J A`, the
Killing form is

$`\kappa(X, Y) = (n - 2 \varepsilon) \operatorname{trace}(X Y)`.

A matrix $`A` lies in this Lie algebra exactly when the operator
$`\operatorname{transposeConj}(J) : Z \mapsto J^{-1} Z^T J` sends it to $`-A`
({name}`TauCeti.mem_skewAdjointMatricesLieSubalgebra_iff_transposeConj_eq_neg`), and this operator
is an involution of the matrices ({name}`Matrix.transposeConj_transposeConj`). So
$`Z \mapsto Z - J^{-1} Z^T J` maps $`\operatorname{gl}(n, K)` onto the Lie algebra, acting on it as
multiplication by two. The operator $`ad X \circ ad Y` of $`\operatorname{gl}(n, K)` preserves the
Lie algebra, so twice its trace there is its trace on $`\operatorname{gl}(n, K)`, which is
$`2 n \operatorname{trace}(X Y)` ({name}`Matrix.killingForm_apply`), minus the trace of its
composite with $`Z \mapsto J^{-1} Z^T J`, which is $`4 \varepsilon \operatorname{trace}(X Y)`.

## Main results

* {forward}`TauCeti.killingForm_skewAdjointMatricesLieSubalgebra_apply`:
  $`\kappa(X, Y) = (n - 2 \varepsilon) \operatorname{trace}(X Y)` on
  $`\operatorname{skewAdjointMatricesLieSubalgebra}(J)` for an invertible $`J` with
  $`J^T = \varepsilon \cdot J`.

## References

* W. Fulton and J. Harris, _Representation Theory_, Lectures 16 and 18 (the symplectic and
  orthogonal Lie algebras).
* A. W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter I (the Killing forms of the classical Lie algebras).
-/

public section

open Matrix _root_.LieAlgebra LieModule

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [DecidableEq n] [Fintype n] {K : Type*} [Field K] {J : Matrix n n K} {ε : K}

/-- For $`A, B` skew-adjoint for an invertible
{name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J` with
$`J^T = \varepsilon \cdot J`, the operator $`Z \mapsto J^{-1} [A, [B, Z]]^T J` of the matrices has
trace $`4 \varepsilon \operatorname{trace}(A B)`. -/
private theorem trace_transposeConj_comp_ad_comp_ad (hJ : Jᵀ = ε • J) (hJu : IsUnit J)
    {A B : Matrix n n K} (hA : A ∈ skewAdjointMatricesLieSubalgebra J)
    (hB : B ∈ skewAdjointMatricesLieSubalgebra J) :
    LinearMap.trace K _ (transposeConj J ∘ₗ ad K _ A ∘ₗ ad K _ B) = 4 * ε * (A * B).trace := by
  have hA' := (mem_skewAdjointMatricesLieSubalgebra_iff_transposeConj_eq_neg hJu).mp hA
  have hB' := (mem_skewAdjointMatricesLieSubalgebra_iff_transposeConj_eq_neg hJu).mp hB
  have hBA : transposeConj J (B * A) = A * B := by
    rw [transposeConj_mul hJu, hA', hB', neg_mul_neg]
  rw [transposeConj_apply] at hA' hB' hBA
  have hJJ : J⁻¹ * J = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det J).mp hJu)
  have hl : transposeConj J ∘ₗ LinearMap.mulLeft K (A * B) =
      transposeConj J ∘ₗ LinearMap.mulLeft K (A * B) ∘ₗ LinearMap.mulRight K 1 := by
    ext1 Z; simp
  have hr : transposeConj J ∘ₗ LinearMap.mulRight K (B * A) =
      transposeConj J ∘ₗ LinearMap.mulLeft K 1 ∘ₗ LinearMap.mulRight K (B * A) := by
    ext1 Z; simp
  rw [ad_comp_ad]
  simp only [LinearMap.comp_add, LinearMap.comp_sub, map_add, map_sub]
  rw [hl, hr]
  simp only [trace_transposeConj_comp_mulLeft_comp_mulRight, hJ, Matrix.mul_smul,
    Matrix.smul_mul, trace_smul, smul_eq_mul, transpose_one, Matrix.mul_one, hJJ, Matrix.one_mul,
    hA', hB', hBA, neg_mul, trace_neg, trace_mul_comm B A]
  ring

variable [NeZero (2 : K)]

/-- Twice the Killing form of the skew-adjoint matrix Lie algebra of an invertible
{name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J` with
$`J^T = \varepsilon \cdot J` is twice $`(n - 2 \varepsilon) \operatorname{trace}(X Y)`. -/
private theorem two_mul_killingForm_skewAdjointMatricesLieSubalgebra_apply (hJ : Jᵀ = ε • J)
    (hJu : IsUnit J) (X Y : skewAdjointMatricesLieSubalgebra J) :
    2 * killingForm K (skewAdjointMatricesLieSubalgebra J) X Y =
      2 * ((Fintype.card n - 2 * ε) * ((X : Matrix n n K) * Y).trace) := by
  set L := ad K (Matrix n n K) X ∘ₗ ad K (Matrix n n K) Y with hL
  -- `Z ↦ Z - J⁻¹ Zᵀ J` maps the matrices to the skew-adjoint matrices, as twice the identity
  -- on them.
  let P : Matrix n n K →ₗ[K] skewAdjointMatricesLieSubalgebra J :=
    LinearMap.codRestrict (skewAdjointMatricesLieSubalgebra J).toSubmodule
      (LinearMap.id - transposeConj J) fun Z ↦
        (mem_skewAdjointMatricesLieSubalgebra_iff_transposeConj_eq_neg hJu).mpr (by
          rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub,
            transposeConj_transposeConj hJ hJu, neg_sub])
  -- `P` lands in the subtype of the submodule underlying the Lie subalgebra, which is the
  -- subtype of the Lie subalgebra itself, so `LinearMap.codRestrict_apply` computes it.
  have hP (Z : Matrix n n K) : (P Z : Matrix n n K) = Z - transposeConj J Z :=
    LinearMap.codRestrict_apply _ _ Z
  have h1 : P ∘ₗ L ∘ₗ (skewAdjointMatricesLieSubalgebra J).incl.toLinearMap =
      (2 : K) • (ad K _ X ∘ₗ ad K _ Y) := by
    ext1 W
    have hW : transposeConj J (L W) = -L W := by
      refine (mem_skewAdjointMatricesLieSubalgebra_iff_transposeConj_eq_neg hJu).mp ?_
      exact (skewAdjointMatricesLieSubalgebra J).lie_mem X.property
        ((skewAdjointMatricesLieSubalgebra J).lie_mem Y.property W.property)
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hP, LieHom.coe_toLinearMap,
      LieSubalgebra.coe_incl, hW, sub_neg_eq_add]
    simp [hL, two_smul]
  have h2 : (skewAdjointMatricesLieSubalgebra J).incl.toLinearMap ∘ₗ P =
      LinearMap.id - transposeConj J := by
    ext1 Z
    rw [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, hP,
      LinearMap.sub_apply, LinearMap.id_apply]
  -- Cycling the trace moves the computation to the matrices.
  have htrace :
      LinearMap.trace K _ (P ∘ₗ L ∘ₗ (skewAdjointMatricesLieSubalgebra J).incl.toLinearMap) =
        LinearMap.trace K _ L - LinearMap.trace K _ (transposeConj J ∘ₗ L) := by
    rw [← LinearMap.comp_assoc, ← LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, h2,
      LinearMap.sub_comp, map_sub, LinearMap.id_comp]
  rw [h1, map_smul, smul_eq_mul, ← killingForm_apply_apply] at htrace
  rw [htrace, hL, ← killingForm_apply_apply, Matrix.killingForm_apply,
    IsSkewAdjoint.trace_eq_zero ((isUnit_iff_isUnit_det J).mp hJu).mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero two_ne_zero)
      ((mem_skewAdjointMatricesSubmodule J _).mp X.property),
    trace_transposeConj_comp_ad_comp_ad hJ hJu X.property Y.property]
  ring

/-- *The Killing form of a skew-adjoint matrix Lie algebra*: on the Lie algebra of the matrices
skew-adjoint for an invertible $`n \times n` matrix
{name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J` with
$`J^T = \varepsilon \cdot J`, $`\kappa(X, Y) = (n - 2 \varepsilon) \operatorname{trace}(X Y)`, over
every field of characteristic other than two. The orthogonal Lie algebras are the case
$`\varepsilon = 1`, the symplectic Lie algebra the case $`\varepsilon = -1`. -/
theorem killingForm_skewAdjointMatricesLieSubalgebra_apply (hJ : Jᵀ = ε • J) (hJu : IsUnit J)
    (X Y : skewAdjointMatricesLieSubalgebra J) :
    killingForm K (skewAdjointMatricesLieSubalgebra J) X Y =
      (Fintype.card n - 2 * ε) * ((X : Matrix n n K) * Y).trace :=
  mul_left_cancel₀ two_ne_zero
    (two_mul_killingForm_skewAdjointMatricesLieSubalgebra_apply hJ hJu X Y)

end TauCeti
