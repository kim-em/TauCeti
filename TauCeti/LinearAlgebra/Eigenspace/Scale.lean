/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Scaling the vectors of an eigenbasis by a function of the eigenvalues

Let $`K` be an algebra over a field $`k`, $`b` a basis of a $`K`-module $`L` and $`\nu` a family of
elements of $`k` indexed by the basis. For a function $`F : k \to k`,
{forward_lean}`Module.Basis.scale b ν F` is the $`K`-linear map scaling each basis vector $`b(i)`
by $`F(\nu(i))`. When $`b` is an eigenbasis of an operator $`N` with eigenvalues $`\nu`, it acts on
every eigenvector of $`N` of eigenvalue $`\mu` by $`F \mu`: it is the functional calculus $`F(N)`
of the diagonalizable operator $`N`.

## Main definitions

* {forward}`Module.Basis.scale`: the linear map scaling $`b(i)` by $`F(\nu(i))`.

## Main results

* {forward}`Module.Basis.scale_apply_of_eigenvector`: on an eigenvector of eigenvalue $`\mu` of an
  operator diagonal in $`b` with eigenvalues $`\nu`, {forward_lean}`Module.Basis.scale b ν F` acts
  by $`F \mu`.
* {forward}`Module.Basis.equiv_isUnitSMul_apply`: when $`F` is nonzero at every eigenvalue,
  {forward_lean}`Module.Basis.scale b ν F` is the basis equivalence {name}`Module.Basis.equiv` from
  $`b` to the rescaled basis {name}`Module.Basis.isUnitSMul`.
-/

public section

namespace Module.Basis

variable {ι k K L : Type*} [Field k] [CommRing K] [Algebra k K] [AddCommGroup L]
  [Module K L] (b : Basis ι K L) (ν : ι → k)

/-- The linear map scaling the basis vector $`b(i)` by $`F(\nu(i))`. -/
noncomputable def scale (F : k → k) : L →ₗ[K] L :=
  b.constr K fun i ↦ algebraMap k K (F (ν i)) • b i

/-- {lean}`b.scale ν F` sends the basis vector {lean}`b i` to
{lean}`algebraMap k K (F (ν i)) • b i`. -/
@[simp]
theorem scale_apply_basis (F : k → k) (i : ι) :
    b.scale ν F (b i) = algebraMap k K (F (ν i)) • b i :=
  b.constr_basis K _ i

/-- On an eigenvector of eigenvalue {lean}`μ` of an operator {lean}`N` diagonal in {lean}`b` with
eigenvalues {lean}`ν`, {lean}`b.scale ν F` acts by {lean}`F μ`. -/
theorem scale_apply_of_eigenvector [IsDomain K] {N : L →ₗ[K] L}
    (hb : ∀ i, N (b i) = algebraMap k K (ν i) • b i) (F : k → k) {v : L} {μ : k}
    (hv : N v = algebraMap k K μ • v) : b.scale ν F v = algebraMap k K (F μ) • v := by
  refine b.ext_elem fun i ↦ ?_
  rw [b.repr_apply_eq_mul_of_apply_eq_smul b (g := b.scale ν F)
    (w := fun i ↦ algebraMap k K (F (ν i))) (b.scale_apply_basis ν F) v i, map_smul,
    smul_apply, smul_eq_mul]
  by_cases hi : ν i = μ
  · rw [hi]
  · rw [b.repr_eq_zero_of_weight_ne (κ := Unit) (f := fun _ ↦ N)
      (a := fun i _ ↦ algebraMap k K (ν i)) (fun i _ ↦ hb i) (c := fun _ ↦ algebraMap k K μ)
      (fun _ ↦ hv) (fun h ↦ hi ((algebraMap k K).injective (congrFun h ()))), mul_zero, mul_zero]

/-- When {lean}`F` is nonzero at every eigenvalue, {lean}`b.scale ν F` is the basis equivalence from
{lean}`b` to its rescaling {lean}`b.isUnitSMul hF` by the values $`F(\nu(i))`. -/
theorem equiv_isUnitSMul_apply (F : k → k) (hF : ∀ i, IsUnit (algebraMap k K (F (ν i)))) (x : L) :
    b.equiv (b.isUnitSMul hF) (Equiv.refl ι) x = b.scale ν F x := by
  have h : (b.equiv (b.isUnitSMul hF) (Equiv.refl ι) : L →ₗ[K] L) = b.scale ν F :=
    b.ext fun i ↦ by
      rw [LinearEquiv.coe_toLinearMap, equiv_apply, Equiv.refl_apply, isUnitSMul_apply,
        scale_apply_basis]
  exact LinearMap.congr_fun h x

end Module.Basis
