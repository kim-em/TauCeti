/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Degreewise character rescaling of graded algebras

For an $`R`-algebra $`A` internally graded by
$`\mathcal{A} : \iota \to \operatorname{Submodule}(R, A)` over an additive monoid $`\iota`, an
additive character $`\varphi : \operatorname{AddChar}(\iota, R)` induces the degreewise rescaling
endomorphism acting as $`\varphi i \cdot \cdot` on each homogeneous piece $`\mathcal{A} i`. Because
$`\varphi` sends $`0` to $`1` and sums to products, this rescaling is a graded $`R`-algebra
endomorphism and depends multiplicatively on $`\varphi`.

For a free abelian grading group {forward_lean}`ι →₀ ℤ`, any family of unit scalars
$`s : \iota \to R^x` determines an additive character
$`\operatorname{rescaleChar}(s) : \operatorname{AddChar}(\iota \to_0 \mathbb{Z}, R)` sending $`c` to
$`\prod_{i \in \operatorname{supp}(c)} s(i)^{c(i)}`, bundled as a monoid homomorphism in $`s`.

## Main definitions

* {forward}`TauCeti.GradedAlgebra.rescale`: the monoid homomorphism from
  $`\operatorname{AddChar}(\iota, R)` to the graded $`R`-algebra endomorphisms of $`\mathcal{A}`
  sending $`\varphi` to the graded $`R`-algebra endomorphism acting by $`\varphi i \cdot \cdot` on
  $`\mathcal{A} i`.
* {forward}`TauCeti.GradedAlgebra.rescaleChar`: the monoid homomorphism from $`\iota \to R^\times`
  to $`\operatorname{AddChar}(\iota \to_0 \mathbb{Z}, R)` induced by a family of unit scalars.

## Main results

* {forward}`TauCeti.GradedAlgebra.rescale_of_mem` and {forward}`TauCeti.GradedAlgebra.rescale_coe`:
  on $`a \in \mathcal{A} i`,
  $`\operatorname{rescale}(\mathcal{A}, \varphi, a) = \varphi(i) \cdot a`.
* {forward}`TauCeti.GradedAlgebra.decompose_rescale`: rescaling multiplies the degree-$`i`
  homogeneous component of any element by $`\varphi i`.
* {forward}`TauCeti.GradedAlgebra.rescale_mul_apply`: rescalings compose multiplicatively.
* {forward}`TauCeti.GradedAlgebra.rescaleChar_apply`,
  {forward}`TauCeti.GradedAlgebra.rescaleChar_single`, and
  {forward}`TauCeti.GradedAlgebra.rescaleChar_neg_single`: evaluation of
  {forward (full := TauCeti.GradedAlgebra.rescaleChar)}`rescaleChar` on general weights and signed
  basis vectors.

## References

* N. Bourbaki, _Algebra I_, Chapter III, §3.1.
* G. Lusztig, _Introduction to Quantum Groups_, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.1.
-/

public section

open scoped DirectSum

namespace TauCeti.GradedAlgebra

universe uR uι uA

variable {R : Type uR} {ι : Type uι} {A : Type uA}
  [CommSemiring R] [AddMonoid ι] [DecidableEq ι]
  [Semiring A] [Algebra R A] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

private noncomputable def rescaleAlgHom (φ : AddChar ι R) : A →ₐ[R] A :=
  (DirectSum.toAlgebra R (fun i ↦ ↥(𝒜 i)) (fun i ↦ φ i • (𝒜 i).subtype)
    (by simp [AddChar.map_zero_eq_one])
    (fun {i j} ai aj ↦ by
      simp [AddChar.map_add_eq_mul, mul_comm (φ i) (φ j), mul_smul])).comp
    (DirectSum.decomposeAlgEquiv 𝒜).toAlgHom

private theorem rescaleAlgHom_of_mem (φ : AddChar ι R) {i : ι} {a : A} (ha : a ∈ 𝒜 i) :
    rescaleAlgHom 𝒜 φ a = φ i • a := by
  simp only [rescaleAlgHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    DirectSum.decomposeAlgEquiv_apply, DirectSum.decompose_of_mem 𝒜 ha, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of (fun j ↦ (φ j • (𝒜 j).subtype).toAddMonoidHom) _ _ i ⟨a, ha⟩

private noncomputable def rescaleGradedAlgHom (φ : AddChar ι R) : 𝒜 →ₐᵍ[R] 𝒜 where
  toAlgHom := rescaleAlgHom 𝒜 φ
  map_mem {i a} ha := by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rescaleAlgHom_of_mem 𝒜 φ ha]
    exact Submodule.smul_mem (𝒜 i) (φ i) ha

/-- Degreewise rescaling of an internally graded {lean}`R`-algebra {lean}`𝒜` by additive characters
$`\varphi : \operatorname{AddChar}(\iota, R)`, acting as $`\varphi i \cdot \cdot` on each
homogeneous piece $`\mathcal{A} i`, bundled as a monoid homomorphism
{lean}`AddChar ι R →* (𝒜 →ₐᵍ[R] 𝒜)`. -/
noncomputable def rescale : AddChar ι R →* (𝒜 →ₐᵍ[R] 𝒜) where
  toFun := rescaleGradedAlgHom 𝒜
  map_one' := by
    ext a
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | homogeneous x =>
      simp [rescaleGradedAlgHom, rescaleAlgHom_of_mem 𝒜 1 x.property]
  map_mul' φ ψ := by
    ext a
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | homogeneous x =>
      simp [rescaleGradedAlgHom, rescaleAlgHom_of_mem 𝒜 (φ * ψ) x.property,
        rescaleAlgHom_of_mem 𝒜 ψ x.property,
        rescaleAlgHom_of_mem 𝒜 φ (Submodule.smul_mem _ _ x.property), mul_smul]

/-- Rescaling by {lean}`φ : AddChar ι R` multiplies any homogeneous element of degree {lean}`i` by
{lean}`φ i`. -/
theorem rescale_of_mem (φ : AddChar ι R) {i : ι} {a : A} (ha : a ∈ 𝒜 i) :
    rescale 𝒜 φ a = φ i • a :=
  rescaleAlgHom_of_mem 𝒜 φ ha

/-- Subtype-coercion form of {name}`rescale_of_mem`. -/
@[simp]
theorem rescale_coe (φ : AddChar ι R) {i : ι} (a : 𝒜 i) :
    rescale 𝒜 φ a = φ i • (a : A) :=
  rescale_of_mem 𝒜 φ a.property

/-- Rescaling by {lean}`φ` multiplies the degree-{lean}`i` homogeneous component of any element by
{lean}`φ i`. -/
@[simp]
theorem decompose_rescale (φ : AddChar ι R) (a : A) (i : ι) :
    DirectSum.decompose 𝒜 (rescale 𝒜 φ a) i = φ i • DirectSum.decompose 𝒜 a i :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, ← map_directSumDecompose (𝒜 := 𝒜) (ℬ := 𝒜) (rescale 𝒜 φ),
      rescale_coe]

/-- Rescaling by $`\varphi \cdot \psi` is rescaling by {lean}`ψ` followed by rescaling by {lean}`φ`.
-/
theorem rescale_mul_apply (φ ψ : AddChar ι R) (a : A) :
    rescale 𝒜 (φ * ψ) a = rescale 𝒜 φ (rescale 𝒜 ψ a) := by
  simp

section RescaleChar

variable {ι R : Type*} [CommMonoid R]

private noncomputable def rescaleCharFun (s : ι → Rˣ) : AddChar (ι →₀ ℤ) R :=
  (Units.coeHom R).compAddChar
    (AddChar.toAddMonoidHomEquiv.symm
      (Finsupp.bilinearCombination ℤ ℤ (Additive.ofMul ∘ s)).toAddMonoidHom)

private theorem rescaleCharFun_apply (s : ι → Rˣ) (c : ι →₀ ℤ) :
    rescaleCharFun s c = ∏ i ∈ c.support, ((s i ^ c i : Rˣ) : R) := by
  simp only [rescaleCharFun, MonoidHom.coe_compAddChar, Function.comp_apply,
    AddChar.toAddMonoidHomEquiv_symm_apply, LinearMap.toAddMonoidHom_coe,
    Finsupp.bilinearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, toMul_sum,
    toMul_zsmul, toMul_ofMul, map_prod, Units.coeHom_apply]

/-- The additive character $`c \mapsto \prod_{i \in \operatorname{supp}(c)} s(i)^{c(i)}` on
{lean}`ι →₀ ℤ` induced by a family of unit scalars $`s : \iota \to R^x`, bundled as a monoid
homomorphism {lean}`(ι → Rˣ) →* AddChar (ι →₀ ℤ) R`. -/
noncomputable def rescaleChar : (ι → Rˣ) →* AddChar (ι →₀ ℤ) R where
  toFun := rescaleCharFun
  map_one' := by ext c; simp [rescaleCharFun_apply]
  map_mul' s t := by
    ext c
    simp [rescaleCharFun_apply, mul_zpow, Finset.prod_mul_distrib]

/-- Evaluating {lean}`rescaleChar s` at {lean}`c : ι →₀ ℤ` gives the finite product
{lean}`∏ i ∈ c.support, ((s i ^ c i : Rˣ) : R)`. -/
theorem rescaleChar_apply (s : ι → Rˣ) (c : ι →₀ ℤ) :
    rescaleChar s c = ∏ i ∈ c.support, ((s i ^ c i : Rˣ) : R) :=
  rescaleCharFun_apply s c

/-- On a basis vector {lean}`Finsupp.single i 1`, {lean}`rescaleChar s` evaluates to
{lean}`(s i : R)`. -/
@[simp]
theorem rescaleChar_single (s : ι → Rˣ) (i : ι) :
    rescaleChar s (Finsupp.single i 1) = (s i : R) := by
  rw [rescaleChar_apply]
  simp

/-- On {lean}`(-Finsupp.single i 1 : ι →₀ ℤ)`, {lean}`rescaleChar s` evaluates to
{lean}`((s i)⁻¹ : Rˣ)`. -/
@[simp]
theorem rescaleChar_neg_single (s : ι → Rˣ) (i : ι) :
    rescaleChar s (-Finsupp.single i 1) = (((s i)⁻¹ : Rˣ) : R) := by
  rw [rescaleChar_apply]
  simp

end RescaleChar

end TauCeti.GradedAlgebra
