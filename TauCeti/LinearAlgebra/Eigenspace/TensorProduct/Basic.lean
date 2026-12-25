/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenspaces and tensoring with a flat module

Let $`f` be an endomorphism of a module $`S` over a commutative ring $`k`, and $`X` a flat
$`k`-module. The eigenspace inclusion of $`f` at $`\mu` is exact against $`f - \mu`, and tensoring
with $`X` preserves this: the kernel of $`(f - \mu) \otimes id` on $`S \otimes_{k} X` is the image
of $`\operatorname{Eig}(f, \mu) \otimes_{k} X`. Flatness cannot be dropped: for $`S = k` and a
non-zero-divisor $`r \in k`, the $`0`-eigenspace of $`r` is zero, while the kernel of
$`r \otimes id` on $`X` is its $`r`-torsion.

When $`f` is the action of an element $`a` of a $`k`-algebra $`A` acting on $`S`, the endomorphism
$`(f - \mu) \otimes id` is the action of $`a - \mu` on $`S \otimes_{k} X` through the left factor.

A linear map $`l` from $`S` to a vector space over a field $`K` extending $`k` with
$`l \circ f = \mu \cdot l` has a $`K`-linear extension {name}`LinearMap.liftBaseChange` of $`l` over
$`K` to $`K \otimes_{k} S` vanishing on every eigenspace of the base change of $`f` for an
eigenvalue other than $`\mu`.

## Main results

* {forward}`Module.End.exact_rTensor_eigenspace`:
  $`\operatorname{Eig}(f, \mu) \otimes X \to S \otimes X \to S \otimes X` is exact for flat $`X`.
* {forward}`TauCeti.rTensor_lsmul_sub_smul_apply`: $`(a - \mu) \otimes id` acts as $`a - \mu` on the
  left factor.
* {forward}`LinearMap.liftBaseChange_eq_zero_of_mem_eigenspace_baseChange`: the extension of an
  eigenvector of precomposition by $`f` kills the other eigenspaces of the base change of $`f`.
-/

public section

open TensorProduct

variable {k S : Type*} [CommRing k] [AddCommGroup S] [Module k S]

/-- For a flat module {lean}`X`, the eigenspace inclusion of {lean}`f` at {lean}`μ`, tensored with
{lean}`X`, is exact against $`(f - \mu) \otimes id`. -/
theorem Module.End.exact_rTensor_eigenspace (f : Module.End k S) (μ : k) (X : Type*)
    [AddCommGroup X] [Module k X] [Module.Flat k X] :
    Function.Exact ((f.eigenspace μ).subtype.rTensor X) ((f - μ • 1).rTensor X) := by
  refine Module.Flat.rTensor_exact X ?_
  rw [LinearMap.exact_iff, Submodule.range_subtype]
  ext s
  simp [sub_eq_zero]

/-- If $`l(f(v)) = \mu \cdot l(v)` for all $`v`, the {lean}`K`-linear extension of {lean}`l`
vanishes on the eigenspace of the base change of {lean}`f` for every eigenvalue $`\nu \ne \mu`. -/
theorem LinearMap.liftBaseChange_eq_zero_of_mem_eigenspace_baseChange {K N : Type*} [Field K]
    [Algebra k K] [AddCommGroup N] [Module k N] [Module K N] [IsScalarTower k K N]
    (l : S →ₗ[k] N) (f : Module.End k S) {μ ν : K} (hl : ∀ v, l (f v) = μ • l v) (hνμ : ν ≠ μ)
    {X : K ⊗[k] S} (hX : X ∈ Module.End.eigenspace (f.baseChange K) ν) :
    l.liftBaseChange K X = 0 := by
  have hcomm : l.liftBaseChange K ∘ₗ f.baseChange K = μ • l.liftBaseChange K := by
    ext v
    simp [hl]
  have h : ν • l.liftBaseChange K X = μ • l.liftBaseChange K X := by
    simpa [Module.End.mem_eigenspace_iff.1 hX] using LinearMap.congr_fun hcomm X
  exact (smul_eq_zero.1 (by rw [sub_smul, h, sub_self])).resolve_left (sub_ne_zero.2 hνμ)

namespace TauCeti

variable {A : Type*} [Semiring A] [Algebra k A] [Module A S] [IsScalarTower k A S]

/-- $`(a - \mu) \otimes id` acts on $`S \otimes_{k} X` as $`a - \mu` for the action of {lean}`A` on
the left factor. -/
theorem rTensor_lsmul_sub_smul_apply (X : Type*) [AddCommGroup X] [Module k X] (a : A)
    (μ : k) (t : S ⊗[k] X) :
    (Algebra.lsmul k k S a - μ • 1).rTensor X t = a • t - μ • t := by
  induction t using TensorProduct.inductionOn with
  | tmul s x => simp [smul_tmul']
  | add t u ht hu => rw [map_add, ht, hu, smul_add, smul_add]; abel

end TauCeti
