/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Homotopy.Basic
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Homotopy
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic

set_option doc.verso true

/-!
# Homotopy invariance of $`K_0` and $`K_1` for homotopies of star homomorphisms

For C⋆-algebras $`A` and $`B`, possibly without unit, homotopic non-unital ℂ-linear star
homomorphisms $`\varphi_0, \varphi_1 \colon A \to B` ({name}`NonUnitalStarAlgHom.Homotopic`)
induce the same homomorphisms on the nonunital groups $`K_0` ({name}`TauCeti.UnitizationKZero`)
and $`K_1` ({name}`TauCeti.UnitizationKOne`). This is the pointwise homotopy invariance
{name}`TauCeti.UnitizationKZero.map_eq_of_continuous` and
{name}`TauCeti.UnitizationKOne.map_eq_of_continuous` restated for bundled homotopies. Consequently:

* a homotopy equivalence of C⋆-algebras ({name}`TauCeti.StarHomotopyEquiv`) induces isomorphisms
  $`K_0(A) \simeq_{+} K_0(B)` and $`K_1(A) \simeq_{*} K_1(B)`;
* a contractible C⋆-algebra ({name}`TauCeti.IsContractibleCStarAlgebra`) has $`K_0 = 0` and
  $`K_1 = 0`, and every star homomorphism homotopic to $`0`, in particular every star homomorphism
  factoring through a contractible C⋆-algebra, induces the zero map.

The $`K_0` statements only need $`A` to be a complex star algebra, not a C⋆-algebra.
-/

public section

open scoped CStarAlgebra

namespace NonUnitalStarAlgHom.Homotopic

section KZero

variable {A B : Type*} [NonUnitalSemiring A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarModule ℂ A] [NonUnitalCStarAlgebra B] {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}

/-- *Homotopic star homomorphisms induce the same map on $`K_0`.* -/
theorem unitizationKZero_map_eq (h : Homotopic φ₀ φ₁) :
    TauCeti.UnitizationKZero.map φ₀ = TauCeti.UnitizationKZero.map φ₁ := by
  obtain ⟨H⟩ := h
  simpa using TauCeti.UnitizationKZero.map_eq_of_continuous (φ := H.eval)
    H.continuous_eval_apply 0 1

/-- A star homomorphism homotopic to $`0` induces the zero map on $`K_0`. -/
theorem unitizationKZero_map_eq_zero (h : Homotopic φ₀ 0) : TauCeti.UnitizationKZero.map φ₀ = 0 :=
  h.unitizationKZero_map_eq.trans TauCeti.UnitizationKZero.map_zero

end KZero

section KOne

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}

/-- *Homotopic star homomorphisms induce the same map on $`K_1`.* -/
theorem unitizationKOne_map_eq (h : Homotopic φ₀ φ₁) :
    TauCeti.UnitizationKOne.map φ₀ = TauCeti.UnitizationKOne.map φ₁ := by
  obtain ⟨H⟩ := h
  simpa using TauCeti.UnitizationKOne.map_eq_of_continuous (φ := H.eval) H.continuous_eval_apply

/-- A star homomorphism homotopic to $`0` induces the trivial map on $`K_1`. -/
theorem unitizationKOne_map_eq_one (h : Homotopic φ₀ 0) : TauCeti.UnitizationKOne.map φ₀ = 1 :=
  h.unitizationKOne_map_eq.trans TauCeti.UnitizationKOne.map_zero_eq_one

end KOne

end NonUnitalStarAlgHom.Homotopic

namespace TauCeti

namespace StarHomotopyEquiv

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- A homotopy equivalence of C⋆-algebras induces an isomorphism of $`K_0`-groups. -/
noncomputable def unitizationKZeroEquiv (e : StarHomotopyEquiv A B) :
    UnitizationKZero ℂ A ≃+ UnitizationKZero ℂ B :=
  AddMonoidHom.toAddEquiv (UnitizationKZero.map e.toFun) (UnitizationKZero.map e.invFun)
    (by rw [← UnitizationKZero.map_comp, e.left_inv.unitizationKZero_map_eq,
      UnitizationKZero.map_id])
    (by rw [← UnitizationKZero.map_comp, e.right_inv.unitizationKZero_map_eq,
      UnitizationKZero.map_id])

@[simp]
theorem unitizationKZeroEquiv_apply (e : StarHomotopyEquiv A B) (x : UnitizationKZero ℂ A) :
    e.unitizationKZeroEquiv x = UnitizationKZero.map e.toFun x :=
  (rfl)

@[simp]
theorem unitizationKZeroEquiv_symm_apply (e : StarHomotopyEquiv A B)
    (x : UnitizationKZero ℂ B) :
    e.unitizationKZeroEquiv.symm x = UnitizationKZero.map e.invFun x :=
  (rfl)

/-- The $`K_0`-map of the forward map of a homotopy equivalence is bijective. -/
theorem unitizationKZero_map_toFun_bijective (e : StarHomotopyEquiv A B) :
    Function.Bijective (UnitizationKZero.map e.toFun) :=
  e.unitizationKZeroEquiv.bijective

/-- A homotopy equivalence of C⋆-algebras induces an isomorphism of $`K_1`-groups. -/
noncomputable def unitizationKOneEquiv (e : StarHomotopyEquiv A B) :
    UnitizationKOne ℂ A ≃* UnitizationKOne ℂ B :=
  MonoidHom.toMulEquiv (UnitizationKOne.map e.toFun) (UnitizationKOne.map e.invFun)
    (by rw [← UnitizationKOne.map_comp, e.left_inv.unitizationKOne_map_eq,
      UnitizationKOne.map_id])
    (by rw [← UnitizationKOne.map_comp, e.right_inv.unitizationKOne_map_eq,
      UnitizationKOne.map_id])

@[simp]
theorem unitizationKOneEquiv_apply (e : StarHomotopyEquiv A B) (x : UnitizationKOne ℂ A) :
    e.unitizationKOneEquiv x = UnitizationKOne.map e.toFun x :=
  (rfl)

@[simp]
theorem unitizationKOneEquiv_symm_apply (e : StarHomotopyEquiv A B) (x : UnitizationKOne ℂ B) :
    e.unitizationKOneEquiv.symm x = UnitizationKOne.map e.invFun x :=
  (rfl)

/-- The $`K_1`-map of the forward map of a homotopy equivalence is bijective. -/
theorem unitizationKOne_map_toFun_bijective (e : StarHomotopyEquiv A B) :
    Function.Bijective (UnitizationKOne.map e.toFun) :=
  e.unitizationKOneEquiv.bijective

end StarHomotopyEquiv

namespace IsContractibleCStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- *A contractible C⋆-algebra has $`K_0 = 0`.* -/
theorem subsingleton_unitizationKZero (hA : IsContractibleCStarAlgebra A) :
    Subsingleton (UnitizationKZero ℂ A) := by
  have h := hA.unitizationKZero_map_eq_zero
  rw [UnitizationKZero.map_id] at h
  exact subsingleton_of_forall_eq 0 fun x ↦ by simpa using DFunLike.congr_fun h x

/-- *A contractible C⋆-algebra has $`K_1 = 0`.* -/
theorem subsingleton_unitizationKOne (hA : IsContractibleCStarAlgebra A) :
    Subsingleton (UnitizationKOne ℂ A) := by
  have h := hA.unitizationKOne_map_eq_one
  rw [UnitizationKOne.map_id] at h
  exact subsingleton_of_forall_eq 1 fun x ↦ by simpa using DFunLike.congr_fun h x

/-- A star homomorphism factoring through a contractible C⋆-algebra induces zero on $`K_0`. -/
theorem unitizationKZero_map_comp_eq_zero {C D : Type*} [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra D] (hA : IsContractibleCStarAlgebra A) (φ : C →⋆ₙₐ[ℂ] A)
    (ψ : A →⋆ₙₐ[ℂ] D) : UnitizationKZero.map (ψ.comp φ) = 0 :=
  (hA.homotopic_comp_zero φ ψ).unitizationKZero_map_eq_zero

/-- A star homomorphism factoring through a contractible C⋆-algebra induces the trivial map on
$`K_1`. -/
theorem unitizationKOne_map_comp_eq_one {C D : Type*} [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra D] (hA : IsContractibleCStarAlgebra A) (φ : C →⋆ₙₐ[ℂ] A)
    (ψ : A →⋆ₙₐ[ℂ] D) : UnitizationKOne.map (ψ.comp φ) = 1 :=
  (hA.homotopic_comp_zero φ ψ).unitizationKOne_map_eq_one

end IsContractibleCStarAlgebra

end TauCeti
