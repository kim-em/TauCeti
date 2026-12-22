/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of additive groups

The vector group attached to a $`k`-module $`M` is represented by the symmetric bialgebra
$`\operatorname{SymmetricAlgebra}(k, M)`. This file specializes the generic symmetric-bialgebra
base-change equivalence to the rank-one additive group $`\mathbb{G}_a`, and records the
corresponding functor-of-points calculation: if $`A` is a commutative $`K`-algebra, then the
convolution monoid of $`K`-algebra maps out of $`K \otimes_k \operatorname{SymmetricAlgebra}(k, M)`
is the additive monoid of $`k`-linear maps from $`M` to $`A`.

The coordinate result imported from {module}`TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange`
transports the counit and comultiplication, hence is bialgebra-level. No separate antipode or
Hopf-equivalence packaging is asserted here.

The equivalence first restricts a base-changed point along $`m \mapsto 1 \otimes \iota(m)` using
{name (full := TauCeti.AlgHom.baseChangePointsMulEquiv)}`AlgHom.baseChangePointsMulEquiv`, then
applies {name (full := TauCeti.AdditiveGroup.pointsMulEquiv)}`AdditiveGroup.pointsMulEquiv`. The
characteristic lemmas spell out the generator values, the inverse map on scalar multiples of
generators, and the one-dimensional additive group $`\mathbb{G}_a`.

## Main declarations

* {forward}`TauCeti.AdditiveGroup.gaScalarTensorBialgEquiv`: the rank-one specialization for
  $`\mathbb{G}_a`.
* {forward}`TauCeti.AdditiveGroup.gaScalarTensorBialgEquiv_tmul_ι`: its forward coordinate formula.
* {forward}`TauCeti.AdditiveGroup.gaScalarTensorBialgEquiv_tmul_one`: its formula on scalar copies.
* {forward}`TauCeti.AdditiveGroup.gaScalarTensorBialgEquiv_symm_ι`: the inverse formula for the
  additive coordinate.
* {forward}`TauCeti.AdditiveGroup.gaScalarTensorBialgEquiv_one_tmul_gaScalarTensorBialgEquiv_one_tmul`:
  the equivalence is compatible with a scalar tower $`R \to k \to K`.
* {forward}`TauCeti.AdditiveGroup.baseChangePointsMulEquiv`: base-changed vector-group points are
  $`k`-linear maps from $`M` to $`A`.
* {forward}`TauCeti.AdditiveGroup.toAdd_baseChangePointsMulEquiv_apply`: the equivalence reads a
  point on $`1 \otimes \iota(m)`.
* {forward}`TauCeti.AdditiveGroup.baseChangePointsMulEquiv_symm_apply_tmul_ι`: the inverse
  equivalence evaluates scalar multiples of base-changed generators.
* {forward}`TauCeti.AdditiveGroup.gaBaseChangePointsMulEquiv`: the base-changed $`\mathbb{G}_a`
  points are the additive monoid of $`A`.

## References

The coordinate-bialgebra equivalence is {name}`SymmetricAlgebra.scalarTensorBialgEquiv`. The generic
points base-change step is Tau Ceti's
{name (full := TauCeti.AlgHom.baseChangePointsMulEquiv)}`AlgHom.baseChangePointsMulEquiv`; the
vector-group points calculation is Tau Ceti's
{name (full := TauCeti.AdditiveGroup.pointsMulEquiv)}`AdditiveGroup.pointsMulEquiv`. This
specialization follows the API pattern of
{name (scope := "TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.BaseChange")}`TauCeti.RootsOfUnityGroup.baseChangePointsMulEquiv`,
{name (scope := "TauCeti.Algebra.AlgebraicGroup.SplitTorus.BaseChange")}`TauCeti.SplitTorus.baseChangePointsMulEquiv`,
and
{name (scope := "TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange")}`TauCeti.DiagonalizableGroup.baseChangePointsMulEquiv`.
The construction follows W. C. Waterhouse, _Introduction to Affine Group Schemes_, §1.
-/

public section

open SymmetricAlgebra WithConv
open scoped TensorProduct

namespace TauCeti

namespace AdditiveGroup

universe u v w w'

variable {k : Type u} {K : Type v} {A : Type w} {M : Type w'}
variable [CommSemiring k] [CommSemiring K] [CommSemiring A]
variable [Algebra k K] [Algebra K A] [Algebra k A] [IsScalarTower k K A]
variable [AddCommMonoid M] [Module k M]

section CoordinateBialgebra

/-- The bialgebra equivalence on symmetric algebras induced by a linear equivalence. -/
private noncomputable def symmetricAlgebraBialgEquiv {P N : Type*}
    [AddCommMonoid P] [Module K P] [AddCommMonoid N] [Module K N] (e : P ≃ₗ[K] N) :
    SymmetricAlgebra K P ≃ₐc[K] SymmetricAlgebra K N :=
  BialgEquiv.ofAlgEquiv (SymmetricAlgebra.mapEquiv K e)
    (by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro m
      have h :
          (Bialgebra.counitAlgHom K (SymmetricAlgebra K N))
              (SymmetricAlgebra.mapEquiv K e (SymmetricAlgebra.ι K P m)) =
            (Bialgebra.counitAlgHom K (SymmetricAlgebra K P))
              (SymmetricAlgebra.ι K P m) := by
        rw [SymmetricAlgebra.counitAlgHom_eq]
        rw [SymmetricAlgebra.mapEquiv_apply, SymmetricAlgebra.map_apply_ι]
        exact (SymmetricAlgebra.algebraMapInv_ι _).trans
          (SymmetricAlgebra.algebraMapInv_ι _).symm
      exact h)
    (by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro m
      simp [SymmetricAlgebra.comul_ι])

@[simp]
private theorem symmetricAlgebraBialgEquiv_ι {P N : Type*}
    [AddCommMonoid P] [Module K P] [AddCommMonoid N] [Module K N]
    (e : P ≃ₗ[K] N) (p : P) :
    symmetricAlgebraBialgEquiv (K := K) e (SymmetricAlgebra.ι K P p) =
      SymmetricAlgebra.ι K N (e p) :=
  by
    rw [symmetricAlgebraBialgEquiv, BialgEquiv.ofAlgEquiv_apply]
    exact SymmetricAlgebra.mapEquiv_ι K e p

@[simp]
private theorem symmetricAlgebraBialgEquiv_symm_ι {P N : Type*}
    [AddCommMonoid P] [Module K P] [AddCommMonoid N] [Module K N]
    (e : P ≃ₗ[K] N) (n : N) :
    (symmetricAlgebraBialgEquiv (K := K) e).symm (SymmetricAlgebra.ι K N n) =
    SymmetricAlgebra.ι K P (e.symm n) :=
  by
    have h :
        symmetricAlgebraBialgEquiv (K := K) e
            (SymmetricAlgebra.ι K P (e.symm n)) = SymmetricAlgebra.ι K N n := by
      rw [symmetricAlgebraBialgEquiv_ι, LinearEquiv.apply_symm_apply]
    rw [← h, BialgEquiv.symm_apply_apply]

section GaCoordinateBialgebra

/-- *Base change of the additive coordinate bialgebra is the additive coordinate bialgebra over
the new base.*

This is the rank-one specialization of {name}`SymmetricAlgebra.scalarTensorBialgEquiv`,
transported along $`K \otimes_{k} k \simeq K`. -/
noncomputable def gaScalarTensorBialgEquiv :
    K ⊗[k] SymmetricAlgebra k k ≃ₐc[K] SymmetricAlgebra K K :=
  (SymmetricAlgebra.scalarTensorBialgEquiv
      (k := k) (K := K) (M := k)).trans <|
    symmetricAlgebraBialgEquiv (K := K)
      (Algebra.TensorProduct.rid k K K).toLinearEquiv

/-- The $`\mathbb{G}_a` coordinate equivalence sends $`s \otimes \iota(r)` to
{lean}`s • ι K K (algebraMap k K r)`. -/
@[simp]
theorem gaScalarTensorBialgEquiv_tmul_ι (s : K) (r : k) :
    gaScalarTensorBialgEquiv (k := k) (K := K)
        (s ⊗ₜ[k] SymmetricAlgebra.ι k k r) =
      s • SymmetricAlgebra.ι K K (algebraMap k K r) := by
  calc
    _ = symmetricAlgebraBialgEquiv (K := K)
        (Algebra.TensorProduct.rid k K K).toLinearEquiv
          (SymmetricAlgebra.ι K (K ⊗[k] k) (s ⊗ₜ[k] r)) := by
      rw [gaScalarTensorBialgEquiv, BialgEquiv.trans_apply]
      exact congrArg
        (symmetricAlgebraBialgEquiv (K := K)
          (Algebra.TensorProduct.rid k K K).toLinearEquiv)
        (SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι
          (k := k) (K := K) (M := k) s r)
    _ = SymmetricAlgebra.ι K K
        (Algebra.TensorProduct.rid k K K (s ⊗ₜ[k] r)) := by
      exact symmetricAlgebraBialgEquiv_ι (K := K)
        (Algebra.TensorProduct.rid k K K).toLinearEquiv (s ⊗ₜ[k] r)
    _ = _ := by
      rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def,
        mul_comm (algebraMap k K r) s]
      exact map_smul (SymmetricAlgebra.ι K K) s (algebraMap k K r)

/-- The $`\mathbb{G}_a` coordinate equivalence identifies the scalar copy of {lean}`K` on both
sides. -/
@[simp]
theorem gaScalarTensorBialgEquiv_tmul_one (s : K) :
    gaScalarTensorBialgEquiv (k := k) (K := K) (s ⊗ₜ[k] 1) =
      algebraMap K (SymmetricAlgebra K K) s := by
  calc
    _ = symmetricAlgebraBialgEquiv (K := K)
        (Algebra.TensorProduct.rid k K K).toLinearEquiv
          (algebraMap K (SymmetricAlgebra K (K ⊗[k] k)) s) := by
      rw [gaScalarTensorBialgEquiv, BialgEquiv.trans_apply]
      exact congrArg
        (symmetricAlgebraBialgEquiv (K := K)
          (Algebra.TensorProduct.rid k K K).toLinearEquiv)
        (SymmetricAlgebra.scalarTensorBialgEquiv_tmul_one
          (k := k) (K := K) (M := k) s)
    _ = _ := AlgEquiv.commutes
      (symmetricAlgebraBialgEquiv (K := K)
        (Algebra.TensorProduct.rid k K K).toLinearEquiv :
          SymmetricAlgebra K (K ⊗[k] k) ≃ₐ[K] SymmetricAlgebra K K) s

/-- The inverse $`\mathbb{G}_a` coordinate equivalence sends $`\iota(s)` to the pure tensor
$`s \otimes \iota(1)`. -/
@[simp]
theorem gaScalarTensorBialgEquiv_symm_ι (s : K) :
    (gaScalarTensorBialgEquiv (k := k) (K := K)).symm
        (SymmetricAlgebra.ι K K s) =
      s ⊗ₜ[k] SymmetricAlgebra.ι k k 1 := by
  have h :
      gaScalarTensorBialgEquiv (k := k) (K := K)
          (s ⊗ₜ[k] SymmetricAlgebra.ι k k 1) =
        SymmetricAlgebra.ι K K s := by
    rw [gaScalarTensorBialgEquiv_tmul_ι, map_one, ← map_smul]
    simp
  calc
    _ = (gaScalarTensorBialgEquiv (k := k) (K := K)).symm
        (gaScalarTensorBialgEquiv (k := k) (K := K)
          (s ⊗ₜ[k] SymmetricAlgebra.ι k k 1)) := congrArg _ h.symm
    _ = _ := BialgEquiv.symm_apply_apply _ _

/-- *Base change of the $`\mathbb{G}_a` coordinate bialgebra composes in stages.* For a scalar tower
$`R \to k \to K`, extending a coordinate function of $`\mathbb{G}_a` over {lean}`R` to {lean}`k` and
then to {lean}`K` agrees with extending it to {lean}`K` directly. -/
theorem gaScalarTensorBialgEquiv_one_tmul_gaScalarTensorBialgEquiv_one_tmul {R : Type*}
    [CommSemiring R] [Algebra R k] [Algebra R K] [IsScalarTower R k K]
    (y : SymmetricAlgebra R R) :
    gaScalarTensorBialgEquiv (k := k) (K := K)
        (1 ⊗ₜ[k] gaScalarTensorBialgEquiv (k := R) (K := k) (1 ⊗ₜ[R] y)) =
      gaScalarTensorBialgEquiv (k := R) (K := K) (1 ⊗ₜ[R] y) := by
  -- Both sides are multiplicative and additive in `y`, so it suffices to compare them on
  -- scalars and on the generators `ι r`.
  induction y using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, gaScalarTensorBialgEquiv_tmul_one,
      ← Algebra.TensorProduct.tmul_one_eq_one_tmul, gaScalarTensorBialgEquiv_tmul_one,
      ← Algebra.TensorProduct.tmul_one_eq_one_tmul, gaScalarTensorBialgEquiv_tmul_one,
      IsScalarTower.algebraMap_apply R k K, ← IsScalarTower.algebraMap_apply k K]
  | ι r => simp [IsScalarTower.algebraMap_apply R k K]
  | mul a b ha hb =>
    have hk : (1 : k) ⊗ₜ[R] (a * b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hK : (1 : K) ⊗ₜ[R] (a * b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hkK (x z : SymmetricAlgebra k k) : (1 : K) ⊗ₜ[k] (x * z) = (1 ⊗ₜ x) * (1 ⊗ₜ z) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hk, map_mul, hkK, map_mul, ha, hb, hK, map_mul]
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]

end GaCoordinateBialgebra

end CoordinateBialgebra

/-- The {lean}`A`-points of the base change {lean}`K ⊗[k] SymmetricAlgebra k M` of the vector group
on {lean}`M` are the additive monoid of {lean}`k`-linear maps {lean}`M →ₗ[k] A`.

The source is the convolution monoid of {lean}`K`-algebra maps out of the base-changed bialgebra;
the target is written multiplicatively as {lean}`Multiplicative (M →ₗ[k] A)` to match
{name}`MulEquiv`. -/
noncomputable def baseChangePointsMulEquiv :
    WithConv (K ⊗[k] SymmetricAlgebra k M →ₐ[K] A) ≃* Multiplicative (M →ₗ[k] A) :=
  (AlgHom.baseChangePointsMulEquiv (k := k) (K := K)
      (A := SymmetricAlgebra k M) (R := A)).symm.trans
    (pointsMulEquiv (R := k) (M := M) (A := A))

/-- The base-changed vector-group points equivalence reads a point by evaluating it on the
base-changed generator $`1 \otimes \iota(m)`. -/
@[simp]
theorem toAdd_baseChangePointsMulEquiv_apply
    (F : WithConv (K ⊗[k] SymmetricAlgebra k M →ₐ[K] A)) (m : M) :
    Multiplicative.toAdd (baseChangePointsMulEquiv F) m =
      F.ofConv (1 ⊗ₜ[k] ι k M m) := by
  rw [baseChangePointsMulEquiv, MulEquiv.trans_apply, toAdd_pointsMulEquiv_apply,
    AlgHom.baseChangePointsMulEquiv_symm_apply]

/-- The inverse base-changed vector-group points equivalence evaluates scalar multiples of
base-changed generators by scalar multiplication of the corresponding linear-map value. -/
@[simp]
theorem baseChangePointsMulEquiv_symm_apply_tmul_ι
    (φ : Multiplicative (M →ₗ[k] A)) (s : K) (m : M) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (M := M)).symm φ).ofConv
        (s ⊗ₜ[k] ι k M m) =
      s • (Multiplicative.toAdd φ m) := by
  simp [baseChangePointsMulEquiv, pointsMulEquiv_symm_apply]

/-- The inverse base-changed vector-group points equivalence takes the generator indexed by
{lean}`m` to the value of the chosen linear map at {lean}`m`. -/
theorem baseChangePointsMulEquiv_symm_apply_ι
    (φ : Multiplicative (M →ₗ[k] A)) (m : M) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (M := M)).symm φ).ofConv
        (1 ⊗ₜ[k] ι k M m) =
      Multiplicative.toAdd φ m := by
  rw [baseChangePointsMulEquiv_symm_apply_tmul_ι]
  simp

section Ga

variable {A : Type w} [CommSemiring A]
variable [Algebra K A] [Algebra k A] [IsScalarTower k K A]

/-- The base-changed one-dimensional additive group $`\mathbb{G}_a` has {lean}`A`-points the
additive monoid of the value algebra {lean}`A`. -/
noncomputable def gaBaseChangePointsMulEquiv :
    WithConv (K ⊗[k] SymmetricAlgebra k k →ₐ[K] A) ≃* Multiplicative A :=
  (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (M := k)).trans
    (AddEquiv.toMultiplicative (LinearMap.ringLmapEquivSelf k k A).toAddEquiv)

/-- The base-changed $`\mathbb{G}_a` points equivalence reads a point by evaluating it on
$`1 \otimes \iota(1)`. -/
@[simp]
theorem toAdd_gaBaseChangePointsMulEquiv
    (F : WithConv (K ⊗[k] SymmetricAlgebra k k →ₐ[K] A)) :
    Multiplicative.toAdd (gaBaseChangePointsMulEquiv F) =
      F.ofConv (1 ⊗ₜ[k] ι k k 1) := by
  rw [gaBaseChangePointsMulEquiv]
  simp

/-- The inverse base-changed $`\mathbb{G}_a` points equivalence takes the generator
$`1 \otimes \iota(1)` to the chosen value. -/
@[simp]
theorem gaBaseChangePointsMulEquiv_symm_apply_ι (a : Multiplicative A) :
    ((gaBaseChangePointsMulEquiv (k := k) (K := K) (A := A)).symm a).ofConv
        (1 ⊗ₜ[k] ι k k 1) =
      Multiplicative.toAdd a := by
  rw [gaBaseChangePointsMulEquiv, MulEquiv.symm_trans_apply,
    baseChangePointsMulEquiv_symm_apply_ι]
  simp

end Ga

end AdditiveGroup

end TauCeti
