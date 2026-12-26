/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import TauCeti.RepresentationTheory.CoeffTwist
import scripts.DocRoles

set_option doc.verso true

/-!
# Bases and characteristic polynomials of twisted representations

Let $`\sigma` be a ring automorphism of a semiring $`A` and $`V` an $`A`-module. A basis $`b` of
$`V` is also a basis of the $`\sigma`-twist $`V^{\sigma}` ({forward}`TauCeti.CoeffTwist.basis`), and
in it the coordinates of a vector are the $`\sigma`-images of its coordinates in $`b`. So the matrix
of the twist of an endomorphism is the matrix of the endomorphism with $`\sigma` applied to every
entry, and for a representation $`\rho` the characteristic polynomial of $`\rho^{\sigma}(g)` is that
of $`\rho(g)` with $`\sigma` applied to its coefficients
({forward}`Representation.charpoly_coeffTwist_apply`).

## Main definitions

* {forward}`TauCeti.CoeffTwist.basis` $`\sigma` $`b`: the basis $`b` of $`V`, as a
  basis of $`V^{\sigma}`.

## Main results

* {forward}`TauCeti.CoeffTwist.basis_repr_of`: the coordinates of a vector in
  {forward}`TauCeti.CoeffTwist.basis` $`\sigma` $`b` are the $`\sigma`-images of its
  coordinates in $`b`.
* {forward}`Representation.toMatrix_coeffTwist_apply`: the matrix of $`\rho^{\sigma}(g)` is that of
  $`\rho(g)` with $`\sigma` applied to every entry.
* {forward}`Representation.charpoly_coeffTwist_apply`: the characteristic polynomial of
  $`\rho^{\sigma}(g)` is that of $`\rho(g)` with $`\sigma` applied to its coefficients.
-/

public section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

open Module Polynomial

namespace TauCeti

namespace CoeffTwist

variable {A V ι : Type*} [Semiring A] [AddCommMonoid V] [Module A V] (σ : A ≃+* A)

/-- A basis {lean}`b` of {lean}`V` is a basis of the {lean}`σ`-twist of {lean}`V`: the coordinates
of a vector of the twist are the {lean}`σ`-images of its coordinates in {lean}`b`. -/
noncomputable def basis (b : Basis ι A V) : Basis ι A (CoeffTwist σ V) :=
  Basis.ofRepr
    { toFun x := (b.repr ((of σ V).symm x)).mapRange σ (map_zero σ)
      invFun c := of σ V (b.repr.symm (c.mapRange σ.symm (map_zero σ.symm)))
      map_add' x y := by
        ext i
        simp
      map_smul' a x := by
        induction x using CoeffTwist.induction
        ext i
        simp
      left_inv x := by
        induction x using CoeffTwist.induction
        have h (c : ι →₀ A) :
            (c.mapRange σ (map_zero σ)).mapRange σ.symm (map_zero σ.symm) = c := by
          ext
          simp
        simp [h]
      right_inv c := by
        ext i
        simp }

variable {σ}

/-- The coordinates of a vector in {lean}`CoeffTwist.basis σ b` are the {lean}`σ`-images of its
coordinates in {lean}`b`. -/
@[simp]
theorem basis_repr_of (b : Basis ι A V) (v : V) (i : ι) :
    (basis σ b).repr (of σ V v) i = σ (b.repr v i) := by
  simp [basis]

/-- The vectors of {lean}`CoeffTwist.basis σ b` are those of {lean}`b`. -/
@[simp]
theorem basis_apply (b : Basis ι A V) (i : ι) : basis σ b i = of σ V (b i) := by
  classical
  rw [Basis.apply_eq_iff]
  ext j
  simp only [basis_repr_of, Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

/-- The twist of a finite module is finite. -/
instance instModuleFinite [Module.Finite A V] : Module.Finite A (CoeffTwist σ V) :=
  Module.Finite.of_surjective (ofSemilinearEquiv σ V).toLinearMap
    (ofSemilinearEquiv σ V).surjective

/-- The twist of a free module is free. -/
instance instModuleFree [Module.Free A V] : Module.Free A (CoeffTwist σ V) :=
  Module.Free.of_basis (basis σ (Module.Free.chooseBasis A V))

end CoeffTwist

end TauCeti

namespace Representation

open TauCeti

variable {A G V ι : Type*} [Monoid G]

section CommSemiring

variable [CommSemiring A] [AddCommMonoid V] [Module A V] {σ : A ≃+* A}
  {ρ : Representation A G V}

/-- *The matrix of a twisted operator.* In the basis {lean}`CoeffTwist.basis σ b`, the matrix of
$`\rho^{\sigma}(g)` is the matrix of $`\rho(g)` in {lean}`b` with {lean}`σ` applied to every entry.
-/
theorem toMatrix_coeffTwist_apply [Fintype ι] [DecidableEq ι] (b : Basis ι A V) (g : G) :
    LinearMap.toMatrix (CoeffTwist.basis σ b) (CoeffTwist.basis σ b) (ρ.coeffTwist σ g) =
      (LinearMap.toMatrix b b (ρ g)).map (σ : A →+* A) := by
  ext i j
  simp [LinearMap.toMatrix_apply]

end CommSemiring

section CommRing

variable [CommRing A] [AddCommGroup V] [Module A V] {σ : A ≃+* A} {ρ : Representation A G V}

/-- *The characteristic polynomial of a twisted operator*: that of $`\rho(g)` with {lean}`σ` applied
to its coefficients. -/
theorem charpoly_coeffTwist_apply [Module.Free A V] [Module.Finite A V] (g : G) :
    (ρ.coeffTwist σ g).charpoly = (ρ g).charpoly.map (σ : A →+* A) := by
  classical
  let b := Module.Free.chooseBasis A V
  rw [← LinearMap.charpoly_toMatrix (ρ.coeffTwist σ g) (CoeffTwist.basis σ b),
    toMatrix_coeffTwist_apply, Matrix.charpoly_map, LinearMap.charpoly_toMatrix]

end CommRing

end Representation
