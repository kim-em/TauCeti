/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.RingTheory.Finiteness.Projective
public import TauCeti.LinearAlgebra.End.Split
import TauCeti.LinearAlgebra.Determinant.Basic
import Mathlib.LinearAlgebra.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinants of endomorphisms of finite projective modules

Mathlib's {name}`LinearMap.det` is the determinant of an endomorphism of a module with a finite
basis, and is $`1` on every other module. This file defines the determinant
{forward}`LinearMap.projectiveDet`, a monoid homomorphism from {name}`Module.End` $`R` $`M` to $`R`,
of an endomorphism of a finite projective module $`M`, that is, of a finite locally free module,
which need not be free.

Choose a free module $`F` of finite rank with linear maps $`\pi` ($`R`-linear from $`F` to $`M`) and
$`\sigma` ($`R`-linear from $`M` to $`F`) such that $`\pi \circ \sigma = \operatorname{id}`. Then
$`F` is the internal direct sum of the image $`\sigma(M) \cong M` and the kernel of $`\pi`, and the
endomorphism $`\sigma \circ f \circ \pi + (1 - \sigma \circ \pi)` of $`F` is $`f` on the first
summand and the identity on the second. Its determinant does not depend on $`F`, $`\pi` and
$`\sigma` ({forward}`LinearMap.projectiveDet_eq_det_of_comp_eq_id`), by the Weinstein–Aronszajn
identity $`\det(1 + X \circ Y) = \det(1 + Y \circ X)` for linear maps $`X` and $`Y` between free
modules of finite rank ({name}`LinearMap.det_one_add_comp_comm`). This determinant is
{forward (full := LinearMap.projectiveDet)}`projectiveDet` $`f`. Its image in a localization
$`R_{\mathfrak{p}}`, over which $`M_{\mathfrak{p}}` is free, is the determinant of the matrix of
$`f_{\mathfrak{p}}` in a basis ({forward}`LinearMap.projectiveDet_baseChange` and
{forward}`LinearMap.projectiveDet_eq_det`), so it agrees with the determinant defined through local
trivializations.

The determinant is multiplicative, agrees with {name}`LinearMap.det` on free modules, commutes with
arbitrary base change, is invariant under conjugation by linear equivalences, and detects
invertibility. It is the determinant underlying the norm of a finite locally free algebra,
{name (scope := "TauCeti.RingTheory.Norm.Projective")}`Algebra.projectiveNorm`.

## Main definitions

* {forward}`LinearMap.projectiveDet`: the determinant of an endomorphism of a finite projective
  module.

## Main results

* {forward}`LinearMap.projectiveDet_eq_det_of_comp_eq_id`:
  {forward (full := LinearMap.projectiveDet)}`projectiveDet` $`f` is the determinant of
  $`\sigma \circ f \circ \pi + (1 - \sigma \circ \pi)` for every splitting
  $`\pi \circ \sigma = \operatorname{id}` through a free module of finite rank.
* {forward}`LinearMap.projectiveDet_comp` and {forward}`LinearMap.projectiveDet_id`: the determinant
  is multiplicative.
* {forward}`LinearMap.projectiveDet_eq_det`: on a free module of finite rank,
  {forward (full := LinearMap.projectiveDet)}`projectiveDet` is {name}`LinearMap.det`.
* {forward}`LinearMap.projectiveDet_baseChange`: the determinant commutes with base change along any
  ring homomorphism.
* {forward}`LinearMap.projectiveDet_conj`: the determinant is invariant under conjugation by a
  linear equivalence.
* {forward}`LinearMap.isUnit_iff_isUnit_projectiveDet`: an endomorphism is invertible if and only if
  its determinant is a unit.

## References

* O. Goldman, _Determinants in projective modules_, Nagoya Math. J. 18 (1961), 27–36.
* The Stacks Project, Tag 0BIF (the norm of a finite locally free algebra).
-/

public section

open Module

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section Split

variable {F : Type*} [AddCommGroup F] [Module R F]

-- The determinant of `splitEnd π σ h f` does not depend on the splitting.
private theorem det_splitEnd_eq {F' : Type*} [AddCommGroup F'] [Module R F'] [Module.Free R F]
    [Module.Finite R F] [Module.Free R F'] [Module.Finite R F'] (π : F →ₗ[R] M)
    (σ : M →ₗ[R] F) (h : π ∘ₗ σ = id) (π' : F' →ₗ[R] M) (σ' : M →ₗ[R] F')
    (h' : π' ∘ₗ σ' = id) (f : Module.End R M) :
    LinearMap.det (splitEnd π σ h f) = LinearMap.det (splitEnd π' σ' h' f) := by
  have hx (x : M) : π (σ x) = x := congr($h x)
  have hx' (x : M) : π' (σ' x) = x := congr($h' x)
  -- with `X = σ ∘ₗ π'` and `Y = σ' ∘ₗ (f - 1) ∘ₗ π`, `X ∘ₗ Y = σ ∘ₗ (f - 1) ∘ₗ π` and
  -- `Y ∘ₗ X = σ' ∘ₗ (f - 1) ∘ₗ π'`
  have hXY : (σ ∘ₗ π') ∘ₗ (σ' ∘ₗ (f - 1) ∘ₗ π) = σ ∘ₗ (f - 1) ∘ₗ π := by
    ext x
    simp [hx']
  have hYX : (σ' ∘ₗ (f - 1) ∘ₗ π) ∘ₗ (σ ∘ₗ π') = σ' ∘ₗ (f - 1) ∘ₗ π' := by
    ext x
    simp [hx]
  rw [splitEnd_eq_one_add, splitEnd_eq_one_add, ← hXY, ← hYX, det_one_add_comp_comm]

end Split

variable [Module.Finite R M]

section Projective

variable [Module.Projective R M]

/-- The *determinant* of an endomorphism $`f` of a finite projective module {lean}`M`: for a free
module $`F` of finite rank with $`\pi` ($`R`-linear from $`F` to $`M`) and $`\sigma` ($`R`-linear
from $`M` to $`F`) such that $`\pi \circ \sigma = \operatorname{id}`, it is the determinant of the
endomorphism $`\sigma \circ f \circ \pi + (1 - \sigma \circ \pi)` of $`F`, which is $`f` on
$`\sigma(M)` and the identity on $`\ker \pi`. It does not depend on the choice of $`F`, $`\pi` and
$`\sigma` ({forward}`projectiveDet_eq_det_of_comp_eq_id`), and it is {name}`LinearMap.det` when
{lean}`M` is free ({forward}`projectiveDet_eq_det`). -/
noncomputable def projectiveDet : Module.End R M →* R :=
  have h := Module.Finite.exists_comp_eq_id_of_projective R M
  LinearMap.det.comp (splitEnd h.choose_spec.choose h.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec.2.2)

/-- The determinant {lean}`projectiveDet f` is the determinant of
{lean}`σ ∘ₗ f ∘ₗ π + (1 - σ ∘ₗ π)`, for any free module {lean}`F` of finite rank with linear maps
{lean}`π : F →ₗ[R] M` and {lean}`σ : M →ₗ[R] F` such that {lean}`π ∘ₗ σ = id`. -/
theorem projectiveDet_eq_det_of_comp_eq_id {F : Type*} [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = id)
    (f : Module.End R M) :
    projectiveDet f = LinearMap.det (σ ∘ₗ f ∘ₗ π + (1 - σ ∘ₗ π)) := by
  rw [← splitEnd_apply π σ h]
  exact det_splitEnd_eq _ _ _ π σ h f

/-- The projective determinant is a nonzerodivisor exactly when the endomorphism is injective. -/
theorem projectiveDet_mem_nonZeroDivisors_iff (f : Module.End R M) :
    projectiveDet f ∈ nonZeroDivisors R ↔ Function.Injective f := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let g := splitEnd π σ h f
  have hg : Function.Injective g ↔ Function.Injective f := by
    rw [← ker_eq_bot, ← ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
      ← Submodule.subsingleton_iff_eq_bot]
    exact (kerSplitEndEquiv π σ h f).toEquiv.subsingleton_congr
  have hdet : projectiveDet f = LinearMap.det g := by
    rw [projectiveDet_eq_det_of_comp_eq_id π σ h, ← splitEnd_apply π σ h f]
  rw [hdet, ← hg]
  refine ⟨injective_of_det_mem_nonZeroDivisors, ?_⟩
  intro hi
  let b := Pi.basisFun R (Fin n)
  have hb := b.det_mem_nonZeroDivisors (b.linearIndependent.map' g (ker_eq_bot.mpr hi))
  simpa only [b.det_comp, b.det_self, mul_one] using hb

/-- The determinant of a composite is the product of the determinants. -/
@[simp]
theorem projectiveDet_comp (f g : Module.End R M) :
    projectiveDet (f ∘ₗ g) = projectiveDet f * projectiveDet g :=
  projectiveDet.map_mul f g

/-- The determinant of the identity is $`1`. -/
@[simp]
theorem projectiveDet_id : projectiveDet (id : Module.End R M) = 1 :=
  projectiveDet.map_one

/-- The determinant of an endomorphism of a finite projective module commutes with base change:
the determinant of {lean}`f.baseChange A` is the image of the determinant of {lean}`f`. -/
@[simp]
theorem projectiveDet_baseChange (A : Type*) [CommRing A] [Algebra R A] (f : Module.End R M) :
    projectiveDet (f.baseChange A) = algebraMap R A (projectiveDet f) := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have hA : π.baseChange A ∘ₗ σ.baseChange A = id := by
    rw [← baseChange_comp, h, baseChange_id]
  rw [projectiveDet_eq_det_of_comp_eq_id _ _ hA, projectiveDet_eq_det_of_comp_eq_id π σ h,
    ← det_baseChange]
  simp [baseChange_add, baseChange_sub, baseChange_comp, baseChange_one]

/-- The determinant of an endomorphism of a finite projective module is invariant under
conjugation by a linear equivalence. -/
@[simp]
theorem projectiveDet_conj [Module.Finite R N] [Module.Projective R N] (f : Module.End R M)
    (e : M ≃ₗ[R] N) :
    projectiveDet ((e : M →ₗ[R] N) ∘ₗ f ∘ₗ (e.symm : N →ₗ[R] M)) = projectiveDet f := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have he : ((e : M →ₗ[R] N) ∘ₗ π) ∘ₗ (σ ∘ₗ (e.symm : N →ₗ[R] M)) = id := by
    ext x
    simp [← comp_apply π σ, h]
  rw [projectiveDet_eq_det_of_comp_eq_id _ _ he, projectiveDet_eq_det_of_comp_eq_id π σ h]
  congr 1
  ext x
  simp

/-- An endomorphism of a finite projective module is invertible if and only if its determinant is
a unit. -/
theorem isUnit_iff_isUnit_projectiveDet (f : Module.End R M) :
    IsUnit f ↔ IsUnit (projectiveDet f) := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  rw [projectiveDet_eq_det_of_comp_eq_id π σ h, ← splitEnd_apply π σ h,
    ← isUnit_iff_isUnit_det, isUnit_splitEnd_iff]

end Projective

/-- On a free module of finite rank, {name}`projectiveDet` is the determinant {name}`LinearMap.det`.
-/
@[simp]
theorem projectiveDet_eq_det [Module.Free R M] (f : Module.End R M) :
    projectiveDet f = LinearMap.det f := by
  rw [projectiveDet_eq_det_of_comp_eq_id id id (id_comp _)]
  simp [Module.End.one_eq_id]

end LinearMap
