/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ContinuousLift
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import TauCeti.NumberTheory.Padics.SpecialLinearGroup.SymmetricPower
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.MatrixCoefficient
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The algebraic Peter–Weyl theorem on open subgroups of $`\operatorname{SL}_2(\mathbb{Z}_p)^{\iota}`

Let $`H` be a compact subgroup of $`\operatorname{SL}_n(\mathbb{Z}_p)^{\iota}`, $`\iota` finite, and
$`W_k = \bigotimes_i \operatorname{Sym}^{k_i}(K^n)` for a commutative $`\mathbb{Z}_p`-algebra $`K`,
on which $`h \in H` acts by $`\bigotimes_i \operatorname{Sym}^{k_i}(h_i)`. This file extends the
action to the rational Iwasawa algebra: it constructs the $`K`-algebra homomorphism
$`\operatorname{symPowerIwasawaAlgHom} : K \otimes_{\mathbb{Z}_p} \mathbb{Z}_p[[H]] \to \operatorname{End}_K(W_k)`.
For $`n = 2`, an open subgroup $`H` of $`\operatorname{SL}_2(\mathbb{Z}_p)^{\iota}`, for instance
the product $`G_1^{\iota}` of first congruence subgroups, and a field $`K` of characteristic zero,
it is surjective, so $`K[[H]] / \operatorname{Ann}(W_k) \cong \operatorname{End}_K(W_k)`: the
maximal $`W_k`-quotient of $`K[[H]]` is the full matrix algebra. This is the algebraic Peter–Weyl
theorem of Fu and of Ardakov–Wadsley, which turns statements about Iwasawa modules into
multiplicities of the algebraic representations $`W_k`.

The action is integral: in the bases of pure symmetric tensors of standard basis vectors, the matrix
of $`\operatorname{Sym}^{k_i}(h_i)` has entries in $`\mathbb{Z}_p` that are polynomials in the
entries of $`h_i` ({name}`TauCeti.toMatrix_symPowerRep_map`,
{name}`TauCeti.continuous_toMatrix_symPowerRep`). So $`H` acts on the lattice
$`\bigotimes_i \operatorname{Sym}^{k_i}(\mathbb{Z}_p^n)` through a continuous homomorphism into the
compact ring of $`\mathbb{Z}_p`-matrices, which extends to $`\mathbb{Z}_p[[H]]` by the universal
property of the completed group algebra ({name}`TauCeti.completedGroupAlgebra.continuousLift`).
Surjectivity is the absolute irreducibility of $`W_k = \bigotimes_i \operatorname{Sym}^{k_i}(K^2)`
on open subgroups of $`\operatorname{SL}_2(\mathbb{Z}_p)^{\iota}`
({name}`TauCeti.surjective_of_apply_one_tmul_of_eq_piTensorProduct_map`).

## Main definitions

* {forward}`TauCeti.symPowerMatrix`: the integral form a monoid homomorphism from $`H` to the square
  matrices over $`\mathbb{Z}_p` of the action, the Kronecker product of the matrices of
  $`\operatorname{Sym}^{k_i}(h_i)` on $`\operatorname{Sym}^{k_i}(\mathbb{Z}_p^n)`.
* {forward}`TauCeti.symPowerIwasawaAlgHom`: the $`K`-algebra homomorphism
  $`K \otimes_{\mathbb{Z}_p} \mathbb{Z}_p[[H]] \to \operatorname{End}_K\left(\bigotimes_i \operatorname{Sym}^{k_i}(K^n)\right)`
  extending the action of $`H \le \operatorname{SL}_n(\mathbb{Z}_p)^{\iota}`.

## Main results

* {forward}`TauCeti.toMatrix_symPowerIwasawaAlgHom_one_tmul`: $`\mu \in \mathbb{Z}_p[[H]]` acts by
  the image in $`K` of the continuous extension of
  {forward (full := TauCeti.symPowerMatrix)}`symPowerMatrix`, evaluated at $`\mu`.
* {forward}`TauCeti.symPowerIwasawaAlgHom_one_tmul_of`: each $`h \in H` acts by
  $`\bigotimes_i \operatorname{Sym}^{k_i}(h_i)`.
* {forward}`TauCeti.symPowerIwasawaAlgHom_surjective`: for $`n = 2`, open $`H` and $`K` a field of
  characteristic zero, the homomorphism is surjective.
* {forward}`TauCeti.exists_surjective_algHom_end_symPower`: the algebraic Peter–Weyl theorem, as the
  existence of a surjective $`K`-algebra homomorphism extending the action.

## References

* W. Fu, _Sharp bounds for multiplicities of Bianchi modular forms_, Ann. of Math. (2) 200
  (2024), 123–152, §6, (32).
* K. Ardakov and S. Wadsley, *On irreducible representations of compact $`p`-adic analytic
  groups*, Ann. of Math. (2) 178 (2013), 453–557, §§9.2, 11.2–11.3.
-/

public section

open Matrix
open scoped TensorProduct

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

section AlgHom

variable {n : ℕ} {ι : Type*} (H : Subgroup (ι → SpecialLinearGroup (Fin n) ℤ_[p])) (k : ι → ℕ)

/-- The integral form of the action of {lean}`H` on $`W_k = \bigotimes_i \operatorname{Sym}^{k_i}`:
the Kronecker product of the matrices of $`\operatorname{Sym}^{k_i}(h_i)` on
$`\operatorname{Sym}^{k_i}(\mathbb{Z}_p^n)`, in the bases of pure symmetric tensors of standard
basis vectors. Its entries lie in $`\mathbb{Z}_p`, the compact ring over which the completed group
algebra has its universal property. -/
noncomputable def symPowerMatrix [Fintype ι] [DecidableEq ι] :
    H →* Matrix (∀ i, Sym (Fin n) (k i)) (∀ i, Sym (Fin n) (k i)) ℤ_[p] where
  toFun h := Matrix.kroneckerPi fun i ↦ LinearMap.toMatrix
    ((Pi.basisFun ℤ_[p] (Fin n)).symmetricPower (k i))
    ((Pi.basisFun ℤ_[p] (Fin n)).symmetricPower (k i))
    (symPowerRep ℤ_[p] n (k i) (SpecialLinearGroup.toGL (h.val i)))
  map_one' := by
    simp only [OneMemClass.coe_one, Pi.one_apply, map_one, LinearMap.toMatrix_one, kroneckerPi_one]
  map_mul' g h := by
    simp only [Subgroup.coe_mul, Pi.mul_apply, map_mul, LinearMap.toMatrix_mul]
    exact kroneckerPi_mul _ _

/-- The value of {name}`symPowerMatrix` at $`h \in H`: the Kronecker product of the matrices of
$`\operatorname{Sym}^{k_i}(h_i)` on $`\operatorname{Sym}^{k_i}(\mathbb{Z}_p^n)`. -/
@[simp]
theorem symPowerMatrix_apply [Fintype ι] [DecidableEq ι] (h : H) :
    symPowerMatrix H k h = Matrix.kroneckerPi fun i ↦ LinearMap.toMatrix
      ((Pi.basisFun ℤ_[p] (Fin n)).symmetricPower (k i))
      ((Pi.basisFun ℤ_[p] (Fin n)).symmetricPower (k i))
      (symPowerRep ℤ_[p] n (k i) (SpecialLinearGroup.toGL (h.val i))) :=
  (rfl)

/-- The integral form {name}`symPowerMatrix` of the action is continuous, so it extends to
$`\mathbb{Z}_p[[H]]` for compact {lean}`H`. -/
theorem continuous_symPowerMatrix [Fintype ι] [DecidableEq ι] :
    Continuous (symPowerMatrix H k) := by
  refine continuous_pi fun β ↦ continuous_pi fun α ↦ ?_
  simp only [symPowerMatrix_apply, kroneckerPi_apply]
  refine continuous_finsetProd _ fun i _ ↦ ?_
  exact ((continuous_toMatrix_symPowerRep.comp (SpecialLinearGroup.continuous_toGL.comp
    ((continuous_apply i).comp continuous_subtypeVal))).matrix_elem _ _)

/-- Over {lean}`K`, the integral form of the action becomes the matrix of
$`\bigotimes_i \operatorname{Sym}^{k_i}(h_i)` acting on
$`\bigotimes_i \operatorname{Sym}^{k_i}(K^n)`. -/
theorem map_symPowerMatrix [Fintype ι] [DecidableEq ι] (K : Type) [CommRing K]
    [Algebra ℤ_[p] K] (h : H) :
    (symPowerMatrix H k h).map (algebraMap ℤ_[p] K) =
      LinearMap.toMatrix (Basis.piTensorProduct fun i ↦
          (Pi.basisFun K (Fin n)).symmetricPower (k i))
        (Basis.piTensorProduct fun i ↦ (Pi.basisFun K (Fin n)).symmetricPower (k i))
        (PiTensorProduct.map fun i ↦ symPowerRep K n (k i)
          (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] K) (h.val i)))) := by
  simp only [symPowerMatrix_apply, map_kroneckerPi,
    PiTensorProduct.toMatrix_map, SpecialLinearGroup.toGL_map, toMatrix_symPowerRep_map]

variable [CompactSpace H] (K : Type) [CommRing K] [Algebra ℤ_[p] K]

/-- *The Iwasawa algebra acts on $`W_k = \bigotimes_i \operatorname{Sym}^{k_i}(K^n)`.* For a compact
subgroup {lean}`H` of $`\operatorname{SL}_n(\mathbb{Z}_p)^{\iota}`, {lean}`ι` finite, and a
commutative $`\mathbb{Z}_p`-algebra {lean}`K`, the action of $`h \in H` on $`W_k` by
$`\bigotimes_i \operatorname{Sym}^{k_i}(h_i)` extends to a {lean}`K`-algebra homomorphism
$`K \otimes_{\mathbb{Z}_p} \mathbb{Z}_p[[H]] \to \operatorname{End}_K(W_k)`
({forward}`symPowerIwasawaAlgHom_one_tmul_of`).

On $`\mathbb{Z}_p[[H]]` it is the continuous extension
({name}`TauCeti.completedGroupAlgebra.continuousLift`) of the action of {lean}`H` on the
$`\mathbb{Z}_p`-lattice $`\bigotimes_i \operatorname{Sym}^{k_i}(\mathbb{Z}_p^n)`, written in the
bases of pure symmetric tensors of standard basis vectors, with scalars then extended to {lean}`K`.
-/
noncomputable def symPowerIwasawaAlgHom [Fintype ι] [DecidableEq ι] :
    K ⊗[ℤ_[p]] completedGroupAlgebra ℤ_[p] H →ₐ[K]
      Module.End K (⨂[K] i, Sym[K]^(k i)(Fin n → K)) :=
  (Matrix.toLinAlgEquiv (Basis.piTensorProduct fun i ↦
      (Pi.basisFun K (Fin n)).symmetricPower (k i))).toAlgHom.comp
    (Algebra.TensorProduct.lift (Algebra.ofId K _)
      ((Algebra.ofId ℤ_[p] K).mapMatrix.comp
        (completedGroupAlgebra.continuousLift IsCompactModule.of_finite
          (symPowerMatrix H k) (continuous_symPowerMatrix H k)))
      fun x _ ↦ by
        rw [Algebra.ofId_apply]
        exact Algebra.commute_algebraMap_left x _)

/-- *The value of {name}`symPowerIwasawaAlgHom` on a measure.* In the basis of pure tensors of pure
symmetric tensors of standard basis vectors, $`\mu \in \mathbb{Z}_p[[H]]` acts on
$`\bigotimes_i \operatorname{Sym}^{k_i}(K^n)` by the image in {lean}`K` of the continuous extension
of {name}`symPowerMatrix` to $`\mathbb{Z}_p[[H]]`, evaluated at {lean}`μ`. -/
theorem toMatrix_symPowerIwasawaAlgHom_one_tmul [Fintype ι] [DecidableEq ι]
    (μ : completedGroupAlgebra ℤ_[p] H) :
    LinearMap.toMatrix (Basis.piTensorProduct fun i ↦
          (Pi.basisFun K (Fin n)).symmetricPower (k i))
        (Basis.piTensorProduct fun i ↦ (Pi.basisFun K (Fin n)).symmetricPower (k i))
        (symPowerIwasawaAlgHom H k K (1 ⊗ₜ μ)) =
      (completedGroupAlgebra.continuousLift IsCompactModule.of_finite (symPowerMatrix H k)
        (continuous_symPowerMatrix H k) μ).map (algebraMap ℤ_[p] K) := by
  rw [symPowerIwasawaAlgHom, AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
    AlgHom.comp_apply, AlgHom.mapMatrix_apply, AlgEquiv.coe_toAlgHom]
  -- `LinearMap.toMatrix b b` is `LinearMap.toMatrixAlgEquiv b` as a function.
  exact LinearMap.toMatrixAlgEquiv_toLinAlgEquiv _ _

/-- Through {name}`symPowerIwasawaAlgHom`, the group element $`h \in H` acts on
$`\bigotimes_i \operatorname{Sym}^{k_i}(K^n)` by $`\bigotimes_i \operatorname{Sym}^{k_i}(h_i)`. -/
@[simp]
theorem symPowerIwasawaAlgHom_one_tmul_of [Fintype ι] [DecidableEq ι] (h : H) :
    symPowerIwasawaAlgHom H k K (1 ⊗ₜ completedGroupAlgebra.of ℤ_[p] H h) =
      PiTensorProduct.map fun i ↦ symPowerRep K n (k i)
        (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] K) (h.val i))) := by
  apply (LinearMap.toMatrix
    (Basis.piTensorProduct fun i ↦ (Pi.basisFun K (Fin n)).symmetricPower (k i))
    (Basis.piTensorProduct fun i ↦ (Pi.basisFun K (Fin n)).symmetricPower (k i))).injective
  rw [toMatrix_symPowerIwasawaAlgHom_one_tmul, completedGroupAlgebra.continuousLift_of,
    map_symPowerMatrix]

end AlgHom

/-- *The Iwasawa algebra of an open subgroup maps onto $`\operatorname{End}_K(W_k)`.* For an open
subgroup {lean}`H` of $`\operatorname{SL}_2(\mathbb{Z}_p)^{\iota}` and a field {lean}`K` of
characteristic zero, {name}`symPowerIwasawaAlgHom` is surjective. -/
theorem symPowerIwasawaAlgHom_surjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Subgroup (ι → SpecialLinearGroup (Fin 2) ℤ_[p])} [CompactSpace H]
    (hH : IsOpen (H : Set (ι → SpecialLinearGroup (Fin 2) ℤ_[p]))) (k : ι → ℕ)
    {K : Type} [Field K] [CharZero K] [Algebra ℤ_[p] K] :
    Function.Surjective (symPowerIwasawaAlgHom H k K) :=
  surjective_of_apply_one_tmul_of_eq_piTensorProduct_map hH k _
    (symPowerIwasawaAlgHom_one_tmul_of H k K)

/-- *The algebraic Peter–Weyl theorem on an open subgroup of
$`\operatorname{SL}_2(\mathbb{Z}_p)^{\iota}`.* Let {lean}`H` be an open subgroup of
$`\operatorname{SL}_2(\mathbb{Z}_p)^{\iota}`, {lean}`ι` finite, for instance the product
$`G_1^{\iota}` of first congruence subgroups, and let
$`W_k = \bigotimes_i \operatorname{Sym}^{k_i}(K^2)` for a field {lean}`K` of characteristic zero
with a ring homomorphism $`\mathbb{Z}_p \to K`. There is a surjective {lean}`K`-algebra homomorphism
$`\Phi : K \otimes_{\mathbb{Z}_p} \mathbb{Z}_p[[H]] \to \operatorname{End}_K(W_k)` through which
each $`h \in H` acts by $`\bigotimes_i \operatorname{Sym}^{k_i}(h_i)`; so
$`K[[H]] / \operatorname{Ann}(W_k) \cong \operatorname{End}_K(W_k)`, where
$`\operatorname{Ann}(W_k) = \ker \Phi`. Such a $`\Phi` is {name}`symPowerIwasawaAlgHom`, and by
{name}`TauCeti.surjective_of_apply_one_tmul_of_eq_piTensorProduct_map` every {lean}`K`-algebra
homomorphism extending the action is surjective. -/
theorem exists_surjective_algHom_end_symPower {ι : Type*} [Finite ι]
    {H : Subgroup (ι → SpecialLinearGroup (Fin 2) ℤ_[p])}
    (hH : IsOpen (H : Set (ι → SpecialLinearGroup (Fin 2) ℤ_[p]))) (k : ι → ℕ)
    (K : Type) [Field K] [CharZero K] [Algebra ℤ_[p] K] :
    ∃ Φ : K ⊗[ℤ_[p]] completedGroupAlgebra ℤ_[p] H →ₐ[K]
        Module.End K (⨂[K] i, Sym[K]^(k i)(Fin 2 → K)),
      (∀ h : H, Φ (1 ⊗ₜ completedGroupAlgebra.of ℤ_[p] H h) =
        PiTensorProduct.map fun i ↦ symPowerRep K 2 (k i)
          (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] K) (h.val i)))) ∧
      Function.Surjective Φ := by
  have := Fintype.ofFinite ι
  classical
  -- An open subgroup is closed, hence compact in the compact group `SL₂(ℤ_p)^ι`.
  have : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact
  exact ⟨symPowerIwasawaAlgHom H k K, symPowerIwasawaAlgHom_one_tmul_of H k K,
    symPowerIwasawaAlgHom_surjective hH k⟩

end TauCeti
