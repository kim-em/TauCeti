/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Graded.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Product gradings

For families of submodules $`\mathcal{A}` of type {forward_lean}`ι → Submodule R M` and
$`\mathcal{B}` of type {forward_lean}`ι → Submodule R N`, the product grading
{forward}`TauCeti.Graded.prod` 𝒜 ℬ of $`M \times N` has in degree $`p` the pairs $`(x, y)` with
$`x \in \mathcal{A} p` and $`y \in \mathcal{B} p`. As for {name}`LinearMap.IsHomogeneous`, the
grading is a containment condition and no direct-sum decomposition is assumed. When $`\mathcal{A}`
and $`\mathcal{B}` are the pieces of internal gradings, these are the pieces of their product
{name (scope := "TauCeti.Algebra.Module.GradedModule.Prod")}`TauCeti.InternalGrading.prod`
({name (scope := "TauCeti.Algebra.Module.GradedModule.Prod")}`TauCeti.InternalGrading.prod_piece`);
the containment gradings of hypercubes of chain complexes are not internal in general, which is why
the pieces are defined here on their own.

The projections and inclusions of the product have degree zero for the product grading
({forward}`LinearMap.isHomogeneous_fst`, {forward}`LinearMap.isHomogeneous_snd`,
{forward}`LinearMap.isHomogeneous_inl`, {forward}`LinearMap.isHomogeneous_inr`), a map into the
product has degree $`q` exactly when both of its components do
({forward}`LinearMap.isHomogeneous_prod_iff`), and a product of maps of degree $`q` has degree $`q`
({forward}`LinearMap.IsHomogeneous.prodMap`). Combined with the shifts of
{module -checked}`TauCeti.LinearAlgebra.Graded.Shift`, this grades mapping cones: the cone
$`M \times N` of a degree-zero map between complexes whose differentials have degree $`q` is graded
by the product of the shift of the grading of $`M` by $`q` and the grading of $`N`
({name (scope := "TauCeti.Algebra.Homology.SquareZero.Cone")}`LinearMap.IsHomogeneous.mappingCone`).

## Main definitions

* {forward}`TauCeti.Graded.prod`: the product grading of $`M \times N`.

## Main results

* {forward}`LinearMap.isHomogeneous_prod_iff`: a map into a product has degree $`q` exactly when its
  two components do.
* {forward}`LinearMap.IsHomogeneous.prodMap`: a product of maps of degree $`q` has degree $`q`.
-/

public section

namespace TauCeti.Graded

variable {R ι M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The *product grading* of $`M \times N`: its degree-$`p` piece consists of the pairs $`(x, y)`
with $`x` in the degree-$`p` piece of {lean}`𝒜` and $`y` in the degree-$`p` piece of {lean}`ℬ`. -/
def prod (𝒜 : ι → Submodule R M) (ℬ : ι → Submodule R N) : ι → Submodule R (M × N) :=
  fun p ↦ (𝒜 p).prod (ℬ p)

theorem prod_apply (𝒜 : ι → Submodule R M) (ℬ : ι → Submodule R N) (p : ι) :
    prod 𝒜 ℬ p = (𝒜 p).prod (ℬ p) :=
  (rfl)

@[simp]
theorem mem_prod {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N} {p : ι} {x : M × N} :
    x ∈ prod 𝒜 ℬ p ↔ x.1 ∈ 𝒜 p ∧ x.2 ∈ ℬ p :=
  Submodule.mem_prod

end TauCeti.Graded

namespace LinearMap

open TauCeti

variable {R ι M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N}
  {𝒞 : ι → Submodule R P}

/-- A map into a product is homogeneous of degree {lean}`q` for the product grading exactly when
both of its components are. -/
theorem isHomogeneous_prod_iff [Add ι] {f : P →ₗ[R] M} {g : P →ₗ[R] N} {q : ι} :
    IsHomogeneous (f.prod g) 𝒞 (Graded.prod 𝒜 ℬ) q ↔
      IsHomogeneous f 𝒞 𝒜 q ∧ IsHomogeneous g 𝒞 ℬ q := by
  simp only [isHomogeneous_def, prod_apply, Graded.mem_prod]
  exact ⟨fun h ↦ ⟨fun p x hx ↦ (h p x hx).1, fun p x hx ↦ (h p x hx).2⟩,
    fun h p x hx ↦ ⟨h.1 p x hx, h.2 p x hx⟩⟩

/-- Two maps of degree {lean}`q` give a map of degree {lean}`q` into the product. -/
theorem IsHomogeneous.prod [Add ι] {f : P →ₗ[R] M} {g : P →ₗ[R] N} {q : ι}
    (hf : IsHomogeneous f 𝒞 𝒜 q) (hg : IsHomogeneous g 𝒞 ℬ q) :
    IsHomogeneous (f.prod g) 𝒞 (Graded.prod 𝒜 ℬ) q :=
  isHomogeneous_prod_iff.2 ⟨hf, hg⟩

/-- The product of two maps of degree {lean}`q` has degree {lean}`q` for the product gradings. The
maps may be linear over a semiring {lean}`S` other than the semiring {lean}`R` of the gradings. -/
theorem IsHomogeneous.prodMap [Add ι] {S M' N' : Type*} [Semiring S] [AddCommMonoid M']
    [AddCommMonoid N'] [Module R M'] [Module R N'] [Module S M] [Module S N] [Module S M']
    [Module S N'] {𝒜' : ι → Submodule R M'} {ℬ' : ι → Submodule R N'} {f : M →ₗ[S] M'}
    {g : N →ₗ[S] N'} {q : ι} (hf : IsHomogeneous f 𝒜 𝒜' q) (hg : IsHomogeneous g ℬ ℬ' q) :
    IsHomogeneous (f.prodMap g) (Graded.prod 𝒜 ℬ) (Graded.prod 𝒜' ℬ') q :=
  isHomogeneous_def.2 fun _ _ hx ↦ Graded.mem_prod.2
    ⟨hf.map_mem (Graded.mem_prod.1 hx).1, hg.map_mem (Graded.mem_prod.1 hx).2⟩

variable [AddZeroClass ι]

variable (𝒜 ℬ) in
/-- The first projection has degree zero for the product grading. -/
theorem isHomogeneous_fst : IsHomogeneous (fst R M N) (Graded.prod 𝒜 ℬ) 𝒜 0 := by
  rw [isHomogeneous_def]
  intro p x hx
  simpa using (Graded.mem_prod.1 hx).1

variable (𝒜 ℬ) in
/-- The second projection has degree zero for the product grading. -/
theorem isHomogeneous_snd : IsHomogeneous (snd R M N) (Graded.prod 𝒜 ℬ) ℬ 0 := by
  rw [isHomogeneous_def]
  intro p x hx
  simpa using (Graded.mem_prod.1 hx).2

variable (𝒜 ℬ) in
/-- The first inclusion has degree zero for the product grading. -/
theorem isHomogeneous_inl : IsHomogeneous (inl R M N) 𝒜 (Graded.prod 𝒜 ℬ) 0 := by
  rw [isHomogeneous_def]
  intro p x hx
  simpa using hx

variable (𝒜 ℬ) in
/-- The second inclusion has degree zero for the product grading. -/
theorem isHomogeneous_inr : IsHomogeneous (inr R M N) ℬ (Graded.prod 𝒜 ℬ) 0 := by
  rw [isHomogeneous_def]
  intro p x hx
  simpa using hx

end LinearMap
