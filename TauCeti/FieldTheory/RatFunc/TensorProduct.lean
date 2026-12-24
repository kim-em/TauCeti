/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.TensorProduct.FractionRing
import Mathlib.RingTheory.PolynomialAlgebra
import TauCeti.FieldTheory.RatFunc.Map
import TauCeti.RingTheory.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational function fields as fraction rings of tensor products

For any field extension $`K / k` (not necessarily algebraic) and any $`k`-algebra map
$`\operatorname{RatFunc}(k) \to \operatorname{RatFunc}(K)` fixing the indeterminate
{name}`RatFunc.X`, the rational function field $`\operatorname{RatFunc}(K)` is a fraction field of
$`\operatorname{RatFunc}(k) \otimes_{k} K` along any compatible
$`\operatorname{RatFunc}(k) \otimes_{k} K`-algebra structure
({forward}`TauCeti.isFractionRing_ratFunc_tensorProduct`). This follows from identifying
$`k[X] \otimes_{k} K` with $`K[X]` and transferring the fraction-ring property along the
localization $`k[X] \to \operatorname{RatFunc}(k)` via
{name}`TauCeti.isFractionRing_tensorProduct_of_isFractionRing_base_tensorProduct`.

In particular, equipping $`\operatorname{RatFunc}(K)` with the
$`\operatorname{RatFunc}(k) \otimes_{k} K`-algebra structure that multiplies the scalar maps from
$`\operatorname{RatFunc}(k)` and $`K` (the special case
{name}`TauCeti.compositumTensorProductAlgebra` applied to $`k`, $`\operatorname{RatFunc}(k)`, $`K`
and $`\operatorname{RatFunc}(K)`) makes $`\operatorname{RatFunc}(K)` a specified fraction field of
$`\operatorname{RatFunc}(k) \otimes_{k} K`
({forward}`TauCeti.isFractionRing_ratFunc_compositumTensorProductAlgebra`).

## Main declarations

* {forward}`TauCeti.isFractionRing_ratFunc_tensorProduct`: $`\operatorname{RatFunc}(K)` is a
  fraction ring of $`\operatorname{RatFunc}(k) \otimes_{k} K` whenever {name}`algebraMap` from
  $`\operatorname{RatFunc}(k)` to $`\operatorname{RatFunc}(K)` sends {name}`RatFunc.X` to
  {name}`RatFunc.X` and the $`\operatorname{RatFunc}(k)`- and $`K`-scalar maps form scalar towers
  through $`\operatorname{RatFunc}(k) \otimes_{k} K`.
* {forward}`TauCeti.isFractionRing_ratFunc_compositumTensorProductAlgebra`:
  $`\operatorname{RatFunc}(K)` is a fraction ring of $`\operatorname{RatFunc}(k) \otimes_{k} K`
  under {name}`TauCeti.compositumTensorProductAlgebra`.
-/

public section

open scoped Polynomial TensorProduct

namespace TauCeti

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Auxiliary $`k[X] \otimes_{k} K`-algebra structure on {lean}`RatFunc K` via
{lean}`k[X] ⊗[k] K ≃ₐ[k] K[X]`, used to descend {lean}`IsFractionRing K[X] (RatFunc K)` to
{lean}`RatFunc k ⊗[k] K`. -/
@[instance_reducible]
private noncomputable def polynomialTensorRatFuncAlgebra : Algebra (k[X] ⊗[k] K) (RatFunc K) :=
  ((algebraMap K[X] (RatFunc K)).comp
    ((Algebra.TensorProduct.comm k k[X] K).trans (polyEquivTensor k K).symm).toRingHom).toAlgebra

variable [Algebra (RatFunc k) (RatFunc K)] [IsScalarTower k (RatFunc k) (RatFunc K)]

/-- Under {name}`polynomialTensorRatFuncAlgebra`, {name}`algebraMap` sends a pure tensor
{lean}`p ⊗ₜ[k] c` to the product of the constant image of {lean}`c` and the image of {lean}`p` via
{lean}`RatFunc k`. -/
private theorem algebraMap_polynomialTensorRatFuncAlgebra_tmul
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X) (p : k[X]) (c : K) :
    letI := polynomialTensorRatFuncAlgebra (k := k) (K := K)
    algebraMap (k[X] ⊗[k] K) (RatFunc K) (p ⊗ₜ[k] c) =
      algebraMap K (RatFunc K) c *
        algebraMap (RatFunc k) (RatFunc K) (algebraMap k[X] (RatFunc k) p) := by
  let _ := polynomialTensorRatFuncAlgebra (k := k) (K := K)
  have halg : algebraMap (k[X] ⊗[k] K) (RatFunc K) (p ⊗ₜ[k] c) =
      algebraMap K[X] (RatFunc K) ((polyEquivTensor k K).symm (c ⊗ₜ[k] p)) := rfl
  rw [halg, polyEquivTensor_symm_apply_tmul_eq_smul, Algebra.smul_def]
  simp [algebraMap_ratFunc_algebraMap_polynomial hX]

/-- *{lean}`RatFunc K` is a fraction field of {lean}`RatFunc k ⊗[k] K`*, for any {lean}`k`-algebra
map {lean}`RatFunc k → RatFunc K` sending $`X` to $`X` and any compatible
{lean}`RatFunc k ⊗[k] K`-algebra structure on {lean}`RatFunc K`. Here $`K/k` may be transcendental.
-/
theorem isFractionRing_ratFunc_tensorProduct
    [Algebra (RatFunc k ⊗[k] K) (RatFunc K)]
    [IsScalarTower (RatFunc k) (RatFunc k ⊗[k] K) (RatFunc K)]
    [IsScalarTower K (RatFunc k ⊗[k] K) (RatFunc K)]
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X) :
    IsFractionRing (RatFunc k ⊗[k] K) (RatFunc K) := by
  -- Identify `k[X] ⊗[k] K` with the polynomial ring `K[X]`, whose fraction field is `RatFunc K`.
  let e : k[X] ⊗[k] K ≃ₐ[k] K[X] :=
    (Algebra.TensorProduct.comm k k[X] K).trans (polyEquivTensor k K).symm
  have : IsDomain (k[X] ⊗[k] K) := e.toMulEquiv.isDomain
  let _ := polynomialTensorRatFuncAlgebra (k := k) (K := K)
  have : IsFractionRing (k[X] ⊗[k] K) (RatFunc K) :=
    _root_.IsFractionRing.of_ringEquiv_left e.toRingEquiv fun _ ↦ rfl
  refine isFractionRing_tensorProduct_of_isFractionRing_base_tensorProduct
    (k := k) (A := k[X]) (F := RatFunc k) (K := K) (Q := RatFunc K) fun p c ↦ ?_
  rw [algebraMap_polynomialTensorRatFuncAlgebra_tmul hX, algebraMap_tensorProduct_tmul, mul_comm]

/-- *{lean}`RatFunc K` is a fraction field of {lean}`RatFunc k ⊗[k] K`* under
{name}`TauCeti.compositumTensorProductAlgebra` whenever {lean}`algebraMap (RatFunc k) (RatFunc K)`
fixes $`X`. -/
theorem isFractionRing_ratFunc_compositumTensorProductAlgebra
    (hX : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X) :
    letI := compositumTensorProductAlgebra k (RatFunc k) K (RatFunc K)
    IsFractionRing (RatFunc k ⊗[k] K) (RatFunc K) := by
  let _ := compositumTensorProductAlgebra k (RatFunc k) K (RatFunc K)
  have := isScalarTower_left_compositumTensorProductAlgebra (k := k) (F := RatFunc k) (k' := K)
    (F' := RatFunc K)
  have := isScalarTower_right_compositumTensorProductAlgebra (k := k) (F := RatFunc k) (k' := K)
    (F' := RatFunc K)
  exact isFractionRing_ratFunc_tensorProduct hX

end TauCeti
