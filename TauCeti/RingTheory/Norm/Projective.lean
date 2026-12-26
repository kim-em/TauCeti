/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Norm.Transitivity
public import TauCeti.LinearAlgebra.Determinant.Projective.Basic
public import TauCeti.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.IsTensorProduct.Pushout
-- `baseChangeTowerAlgEquiv` and its comparison with `rTensor` are used only in the proof of
-- `Algebra.projectiveNorm_rTensor`.
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The norm of a finite locally free algebra

Let $`S` be an $`R`-algebra which is finite projective as an $`R`-module, that is, finite locally
free over $`R`. Mathlib's {name}`Algebra.norm` $`R` is the determinant of multiplication when $`S`
has a finite basis over $`R`, and is $`1` otherwise. This file defines the norm
{forward}`Algebra.projectiveNorm` $`R`, a monoid homomorphism from $`S` to $`R` as the determinant
{name}`LinearMap.projectiveDet` of multiplication, which is defined for every finite projective
module. It agrees with {name}`Algebra.norm` $`R` when $`S` is free
({forward}`Algebra.projectiveNorm_eq_norm`), commutes with arbitrary base change
({forward}`Algebra.projectiveNorm_baseChange_tmul`), is invariant under isomorphisms of algebras,
and detects units.

Geometrically, for a finite locally free morphism
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R`, this is the norm
$`\operatorname{Norm}_{S/R} \colon S \to R` of functions, whose compatibility with base change is
the compatibility of the norm with pullback along every
$`\operatorname{Spec} A \longrightarrow \operatorname{Spec} R`. Full sets of sections of a finite
locally free scheme over a base are defined by an identity between this norm and a product of values
of sections, required after every base change (Katz–Mazur, _Arithmetic Moduli of Elliptic Curves_,
1.8).

## Main definitions

* {forward}`Algebra.projectiveNorm` $`R`: the norm of a finite projective $`R`-algebra.

## Main results

* {forward}`Algebra.projectiveNorm_eq_norm`: for a free algebra of finite rank,
  {forward (full := Algebra.projectiveNorm)}`projectiveNorm` is {name}`Algebra.norm`.
* {forward}`Algebra.projectiveNorm_baseChange_tmul`: the norm commutes with base change along any
  ring homomorphism.
* {forward}`Algebra.projectiveNorm_rTensor`: the norm commutes with the base change map
  $`A \otimes_{R} S \to A' \otimes_{R} S` of an $`R`-algebra map from $`A` to $`A'`.
* {forward}`Algebra.projectiveNorm_eq_of_algEquiv`: the norm is invariant under isomorphisms of
  algebras.
* {forward}`Algebra.isUnit_projectiveNorm_iff`: an element is a unit if and only if its norm is.
* {forward}`Algebra.projectiveNorm_mem_iff`: for a commutative algebra, the norm of $`x` lies in a
  prime $`p` if and only if $`x` lies in some prime over $`p`.
* {forward}`LinearMap.projectiveDet_restrictScalars` and {forward}`Algebra.norm_projectiveNorm`:
  transitivity of the determinant and of the norm in a tower $`R \to S \to C` with $`S` finite free
  over $`R` and $`C` finite projective over $`S`, extending Mathlib's
  {name}`LinearMap.det_restrictScalars` and {name}`Algebra.norm_norm`.

## References

* The Stacks Project, Tag 0BIF (the norm of a finite locally free algebra).
* N. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, 1.8.
-/

public section

open Module TensorProduct

namespace Algebra

variable (R : Type*) {S : Type*} [CommRing R] [Ring S] [Algebra R S] [Module.Finite R S]

section Projective

variable [Module.Projective R S]

/-- The *norm* of an element $`x` of an {lean}`R`-algebra {lean}`S` which is finite projective as an
{lean}`R`-module: the determinant {name}`LinearMap.projectiveDet` of multiplication by $`x`. It is
{name}`Algebra.norm` $`R` applied to $`x` when {lean}`S` is free over {lean}`R`
({forward}`projectiveNorm_eq_norm`). -/
@[stacks 0BIF "Norm"]
noncomputable def projectiveNorm : S →* R :=
  LinearMap.projectiveDet.comp (lmul R S).toRingHom.toMonoidHom

theorem projectiveNorm_apply (x : S) :
    projectiveNorm R x = LinearMap.projectiveDet (lmul R S x) :=
  (rfl)

variable {R}

/-- The norm of a finite projective algebra commutes with base change: the norm of $`1 \otimes x` in
$`A \otimes_{R} S` over {lean}`A` is the image in {lean}`A` of the norm of {lean}`x` over {lean}`R`.
-/
@[simp]
theorem projectiveNorm_baseChange_tmul (A : Type*) [CommRing A] [Algebra R A] (x : S) :
    projectiveNorm A ((1 : A) ⊗ₜ[R] x) = algebraMap R A (projectiveNorm R x) := by
  rw [projectiveNorm_apply, projectiveNorm_apply, ← baseChange_lmul,
    LinearMap.projectiveDet_baseChange]

/-- The norm of a finite projective algebra is invariant under isomorphisms of algebras. -/
theorem projectiveNorm_eq_of_algEquiv {T : Type*} [Ring T] [Algebra R T] [Module.Finite R T]
    [Module.Projective R T] (e : S ≃ₐ[R] T) (x : S) :
    projectiveNorm R (e x) = projectiveNorm R x := by
  have h : lmul R T (e x) = (e.toLinearEquiv : S →ₗ[R] T) ∘ₗ lmul R S x ∘ₗ
      (e.toLinearEquiv.symm : T →ₗ[R] S) := by
    ext y
    simp
  rw [projectiveNorm_apply, projectiveNorm_apply, h, LinearMap.projectiveDet_conj]

/-- The norm of a finite projective algebra commutes with base change across a pushout.
Finiteness and projectivity of the base change follow from the pushout. -/
theorem projectiveNorm_algebraMap_of_isPushout
    {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A C] [Algebra B C]
    [IsScalarTower R A C] [IsScalarTower R B C] [Algebra.IsPushout R B A C]
    [Module.Finite R A] [Module.Projective R A] (a : A) :
    letI : IsPushout R A B C := IsPushout.symm inferInstance
    letI : Module.Finite B C := Module.Finite.of_isPushout R A B C
    letI : Module.Projective B C := Module.Projective.of_isPushout R A B C
    Algebra.projectiveNorm B (algebraMap A C a) = algebraMap R B (Algebra.projectiveNorm R a) := by
  let : IsPushout R A B C := IsPushout.symm inferInstance
  let : Module.Finite B C := Module.Finite.of_isPushout R A B C
  let : Module.Projective B C := Module.Projective.of_isPushout R A B C
  let e := Algebra.IsPushout.equiv R B A C
  have h := Algebra.projectiveNorm_eq_of_algEquiv e ((1 : B) ⊗ₜ[R] a)
  rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul, Algebra.projectiveNorm_baseChange_tmul] at h
  exact h

/-- An element of a finite projective algebra is a unit if and only if its norm is a unit. -/
@[simp]
theorem isUnit_projectiveNorm_iff {x : S} : IsUnit (projectiveNorm R x) ↔ IsUnit x := by
  rw [projectiveNorm_apply, ← LinearMap.isUnit_iff_isUnit_projectiveDet, lmul_isUnit_iff]

end Projective

/-- Over a finite projective commutative algebra, the norm is a nonzerodivisor exactly
when its source element is a nonzerodivisor. -/
theorem projectiveNorm_mem_nonZeroDivisors_iff (R : Type*) {A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A] (a : A) :
    projectiveNorm R a ∈ nonZeroDivisors R ↔ a ∈ nonZeroDivisors A := by
  rw [projectiveNorm_apply, LinearMap.projectiveDet_mem_nonZeroDivisors_iff,
    congrFun (Algebra.coe_lmul_eq_mul (R := R) (A := A)) a]
  exact TauCeti.isSMulRegular_iff_mem_nonZeroDivisors a

/-- For an algebra which is free of finite rank, {name}`projectiveNorm` is the norm
{name}`Algebra.norm`.

Use this comparison explicitly: automatic rewriting to {name}`norm` would hide the unit-detection
and base-change simplification rules for {name}`projectiveNorm`. -/
theorem projectiveNorm_eq_norm [Module.Free R S] (x : S) : projectiveNorm R x = norm R x := by
  rw [projectiveNorm_apply, LinearMap.projectiveDet_eq_det, norm_apply]

end Algebra

section BaseChange

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] [Module.Finite R S]
  [Module.Projective R S]

/-- The norm of a finite projective algebra commutes with base change along an {lean}`R`-algebra map
{lean}`φ : A →ₐ[R] A'`: the norm over {lean}`A'` of the image of $`x \in A \otimes_{R} S` in
$`A' \otimes_{R} S` is the image under {lean}`φ` of the norm of {lean}`x` over {lean}`A`. -/
theorem Algebra.projectiveNorm_rTensor {A A' : Type*} [CommRing A] [Algebra R A] [CommRing A']
    [Algebra R A'] (φ : A →ₐ[R] A') (x : A ⊗[R] S) :
    projectiveNorm A' (Algebra.TensorProduct.rTensor S φ x) = φ (projectiveNorm A x) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower R A A' := .of_algHom φ
  have hφ : IsScalarTower.toAlgHom R A A' = φ := AlgHom.ext fun a ↦ by
    rw [IsScalarTower.toAlgHom_apply, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
  -- `A' ⊗[R] S` is the base change of `A ⊗[R] S` along `φ`
  rw [← projectiveNorm_eq_of_algEquiv
      (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R A S A').symm, ← hφ,
    Algebra.TensorProduct.baseChangeTowerAlgEquiv_symm_rTensor,
    projectiveNorm_baseChange_tmul, IsScalarTower.toAlgHom_apply]

end BaseChange

section Primes

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
  [Module.Projective R S]

/-- The norm of {lean}`x` lies in a prime {lean}`p` of {lean}`R` if and only if {lean}`x` lies in
some prime of {lean}`S` over {lean}`p`: geometrically, the zero locus of
$`\operatorname{Norm}_{S/R}(x)` on $`\operatorname{Spec} R` is the image of the zero locus of
{lean}`x` on $`\operatorname{Spec} S`. -/
theorem Algebra.projectiveNorm_mem_iff {p : Ideal R} [p.IsPrime] {x : S} :
    projectiveNorm R x ∈ p ↔ ∃ P ∈ p.primesOver S, x ∈ P := by
  -- both sides say that `1 ⊗ x` is not a unit in the fibre `κ(p) ⊗[R] S` over `p`
  rw [← Ideal.algebraMap_residueField_eq_zero, ← projectiveNorm_baseChange_tmul, ← not_ne_iff,
    ← isUnit_iff_ne_zero, isUnit_projectiveNorm_iff, p.isUnit_one_tmul_iff_forall_notMem]
  simp only [not_forall, not_not, Subtype.exists, exists_prop]

end Primes

section Transitivity

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Free R S]
  [Module.Finite R S]

/-- *Transitivity of the determinant* for a finite projective module over a finite free algebra: if
{lean}`S` is finite free over {lean}`R` and {lean}`M` is a finite projective {lean}`S`-module, the
determinant over {lean}`R` of an {lean}`S`-linear endomorphism {lean}`f` of {lean}`M` is the norm
from {lean}`S` to {lean}`R` of its determinant over {lean}`S`. This extends Mathlib's
{name}`LinearMap.det_restrictScalars`, where {lean}`M` is free over {lean}`S`. -/
theorem LinearMap.projectiveDet_restrictScalars {M : Type*} [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] [Module.Finite S M] [Module.Projective S M]
    [Module.Finite R M] [Module.Projective R M] (f : Module.End S M) :
    projectiveDet (f.restrictScalars R) = Algebra.norm R (projectiveDet f) := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective S M
  have hR : π.restrictScalars R ∘ₗ σ.restrictScalars R = LinearMap.id := by
    rw [← restrictScalars_comp, h, restrictScalars_id]
  rw [projectiveDet_eq_det_of_comp_eq_id π σ h, projectiveDet_eq_det_of_comp_eq_id _ _ hR,
    ← det_restrictScalars]
  simp only [sub_eq_add_neg, restrictScalars_add, restrictScalars_neg, restrictScalars_comp,
    Module.End.one_eq_id, restrictScalars_id]

/-- *Transitivity of the norm* for a finite projective algebra over a finite free algebra: if
{lean}`S` is finite free over {lean}`R` and {lean}`C` is a finite projective {lean}`S`-algebra, then
$`\operatorname{Norm}_{S/R} \circ \operatorname{Norm}_{C/S} = \operatorname{Norm}_{C/R}`. This
extends Mathlib's {name}`Algebra.norm_norm`, where {lean}`C` is free over {lean}`S`. -/
theorem Algebra.norm_projectiveNorm {C : Type*} [Ring C] [Algebra R C] [Algebra S C]
    [IsScalarTower R S C] [Module.Finite S C] [Module.Projective S C] [Module.Finite R C]
    [Module.Projective R C] (c : C) :
    Algebra.norm R (Algebra.projectiveNorm S c) = Algebra.projectiveNorm R c := by
  rw [Algebra.projectiveNorm_apply, Algebra.projectiveNorm_apply,
    ← LinearMap.projectiveDet_restrictScalars]
  -- multiplication by `c` over `R` is multiplication by `c` over `S` with scalars restricted
  rfl

end Transitivity
