/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.LowDimTopology.Bordered.TypeDD
public import TauCeti.RingTheory.TensorProduct.Grading
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer lifts of the gradings of type $`DD` structures

A type $`DD` structure over differential algebras $`(A, d_A)` and $`(B, d_B)` is a type $`D`
structure over $`A \otimes B` with the differential $`d_A \otimes 1 + 1 \otimes d_B`
({name}`TauCeti.TypeDDStructure`). When $`A` is graded by a group $`G_A` with a central element
$`l_A` and $`B` by a group $`G_B` with a central element $`l_B`, the algebra $`A \otimes B` is
graded by $`G_A \times_\lambda G_B`, recorded through its pullback {name}`TauCeti.tensorGradedPart`
of $`Ag`, $`Bg`, $`l_A` and $`l_B` to $`G_A \times G_B`, and a type $`DD` structure is graded by a
$`G_A \times G_B`-set $`U`, with structure map of degree $`(l_A, 1)`
({module -checked}`TauCeti.LowDimTopology.Bordered.Grading.TypeDD.Basic`).

An *integer lift* of such a grading consists of homomorphisms $`\varphi_A : G_A \to \mathbb{Z}` and
$`\varphi_B : G_B \to \mathbb{Z}` with $`\varphi_A(l_A) = \varphi_B(l_B) = 1`, together with a map
$`\psi : U \to \mathbb{Z}` compatible with the action,
$`\psi((g, h) \cdot u) = \psi(u) - \varphi_A(g) - \varphi_B(h)`. This is an integer lift of the type
$`D` grading ({module -checked}`TauCeti.LowDimTopology.Bordered.Grading.IntegerLift`) for the
homomorphism $`(g, h) \mapsto \varphi_A(g) + \varphi_B(h)` of $`G_A \times G_B` (the
{name}`MonoidHom.coprod` of $`\varphi_A` and $`\varphi_B`), which sends $`(l_A, 1)` to $`1`.
This file proves the lifted total degrees of $`A \otimes B` and of exterior tensor products that
the $`\mathbb{Z}`-cochain specialization of graded type $`DD` structures needs; the specialization
itself is the existing type $`D` one, applied over $`A \otimes B`.

* *The lifted grading of $`A \otimes B`.* Coarsening the parts of $`A \otimes B` along
  $`(g, h) \mapsto \varphi_A(g) + \varphi_B(h)` gives the total-degree grading of the tensor product
  of the lifted gradings of $`A` and $`B`: the part of degree $`k` lies in the sum of the products
  $`\mathcal{A} p \otimes \mathcal{B} q` with $`p + q = k`, as soon as the lifted gradings of $`A`
  and $`B` lie in $`\mathbb{Z}`-gradings $`\mathcal{A}` and $`\mathcal{B}`
  ({forward}`TauCeti.coarsenGrading_tensorGradedPart_le`). This only needs
  $`\varphi_A(l_A) = \varphi_B(l_B)`, which is what makes the lift constant on the classes of
  $`G_A \times_\lambda G_B`.
* *Lifted degrees of type $`DD` structures.* The previous result is the hypothesis h𝒜 of the type
  $`D` lemma
  {name (scope := "TauCeti.LowDimTopology.Bordered.Grading.IntegerLift")}`TauCeti.TypeDStructure.coeff_mem_of_mem_homogeneousMatrices`
  for the group $`G_A \times G_B`, the parts {name}`TauCeti.tensorGradedPart` of $`Ag`, $`Bg`,
  $`l_A` and $`l_B`, the element $`(l_A, 1)` and the homomorphism
  $`(g, h) \mapsto \varphi_A(g) + \varphi_B(h)`, the {name}`MonoidHom.coprod` of $`\varphi_A` and
  $`\varphi_B`. Applied to the coefficient matrix of a graded type $`DD` structure, that lemma gives
  {name}`TauCeti.TypeDStructure.coeff` of $`x` and $`y` the total degree
  $`\psi(gr y) - \psi(gr x) + 1` in the tensor product of $`\mathcal{A}` and $`\mathcal{B}`, the
  degree of the entries of a twisting cochain over $`A \otimes B`. This file adds no separate
  statement of it.
* *Exterior tensor products.* If the coefficients of a type $`D` structure $`N` over $`A` have
  degree $`\operatorname{ind}(y) - \operatorname{ind}(x) + 1` and those of $`N'` over $`B` degree
  $`\operatorname{ind}'(y') - \operatorname{ind}'(x') + 1`, with the idempotents in degree zero,
  then the coefficients of the type $`DD` structure $`N \otimes N'`
  ({name}`TauCeti.TypeDStructure.tensorProductCoeff`) have total degree
  $`\operatorname{ind}(y) + \operatorname{ind}'(y') - (\operatorname{ind}(x) + \operatorname{ind}'(x')) + 1`
  ({forward}`TauCeti.TypeDStructure.tensorProductCoeff_mem_tensorProduct_piece`): the generator
  $`(x, x')` gets the integer $`\operatorname{ind}(x) + \operatorname{ind}'(x')`.

These degrees, with $`\operatorname{ind} = \psi \circ \operatorname{gr}`, are the hypothesis hN of
the existing
{name (scope := "TauCeti.LowDimTopology.Bordered.Grading.IntegerLift")}`TauCeti.TypeDStructure.boxCochainComplex`
for the total-degree grading
{name (scope := "TauCeti.RingTheory.GradedAlgebra.TensorProduct")}`TauCeti.tensorProductGradedAlgebra`
of $`A \otimes B` (when $`\mathcal{A}` and $`\mathcal{B}` are graded algebras). So, over a ring $`R`
of characteristic two, which
{name (scope := "TauCeti.LowDimTopology.Bordered.Grading.IntegerLift")}`TauCeti.TypeDStructure.boxCochainComplex`
requires, the box tensor product of a graded type $`DD` structure with a differential right module
over $`A \otimes B` is a cochain complex of $`R`-modules. Also in characteristic two, when
$`(\mathcal{A}, d_A)` and $`(\mathcal{B}, d_B)` are DG algebras, this grading and the differential
$`d_A \otimes 1 + 1 \otimes d_B` form a DG algebra
({name (scope := "TauCeti.Algebra.Homology.DG.Algebra.TensorProduct")}`TauCeti.isDGAlgebra_ungradedTensorDifferential`,
in {module -checked}`TauCeti.Algebra.Homology.DG.Algebra.TensorProduct`), so the existing
{name (scope := "TauCeti.LowDimTopology.Bordered.Grading.IntegerLift")}`TauCeti.TypeDStructure.boxCochainComplexIsoTwistedCochainComplex`
applies over it and identifies that box tensor product with the twisted complex of the coefficient
matrix. Neither the complex nor the isomorphism is restated here.

## Main results

* {forward}`TauCeti.coarsenGrading_tensorGradedPart_le`: the lifted grading of $`A \otimes B` is
  contained in the tensor product of the lifted gradings of $`A` and $`B`.
* {forward}`TauCeti.TypeDStructure.tensorProductCoeff_mem_tensorProduct_piece`: the coefficients of
  an exterior tensor product of integer-graded type $`D` structures have the sum degrees.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (type $`DD` structures as type $`D` structures over a tensor product of algebras) and §2.5
  (gradings of bimodules by $`G_1 \times_\lambda G_2`-sets).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings by a group with a distinguished central element) and §3.3 (the grading group of the
  bordered algebras and its central element $`\lambda`).
-/

public section

open scoped TensorProduct

namespace TauCeti

section LiftedGrading

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B] {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A}
  {Bg : GB → Submodule R B} {lA : GA} {lB : GB} {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]

/-- *The lifted grading of $`A \otimes B`.* Let $`\varphi_A : G_A \to \mathbb{Z}` and
$`\varphi_B : G_B \to \mathbb{Z}` be homomorphisms with $`\varphi_A(l_A) = \varphi_B(l_B)`, and let
the lifted gradings of {lean}`A` and {lean}`B`, whose degree-{lean}`k` pieces are the sums of the
parts $`Ag(g)` with $`\varphi_A(g) = k` and $`Bg(h)` with $`\varphi_B(h) = k`, lie in
$`\mathbb{Z}`-gradings {lean}`𝒜` and {lean}`ℬ`. Then the sum of the parts of $`A \otimes B` of the
degrees $`(g, h)` with $`\varphi_A(g) + \varphi_B(h) = k` lies in the degree-{lean}`k` piece of the
tensor product of {lean}`𝒜` and {lean}`ℬ`.

The lift of $`G_A \times G_B` is written {lean}`φA.coprod φB`, so that this is the hypothesis
{lean}`h𝒜` of
{name (scope := "TauCeti.LowDimTopology.Bordered.Grading.IntegerLift")}`TauCeti.TypeDStructure.coeff_mem_of_mem_homogeneousMatrices`
over $`A \otimes B`. -/
theorem coarsenGrading_tensorGradedPart_le (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) (hl : φA lA = φB lB)
    (h𝒜 : ∀ k, coarsenGrading Ag (fun g ↦ (φA g).toAdd) k ≤ 𝒜 k)
    (hℬ : ∀ k, coarsenGrading Bg (fun h ↦ (φB h).toAdd) k ≤ ℬ k) (k : ℤ) :
    coarsenGrading (tensorGradedPart Ag Bg lA lB) (fun g ↦ (φA.coprod φB g).toAdd) k ≤
      ((InternalGrading.ofDecomposition 𝒜).tensorProduct
        (InternalGrading.ofDecomposition ℬ)).piece k := by
  refine coarsenGrading_le_iff.2 fun g hg ↦ tensorGradedPart_le_iff.2 fun n a ha b hb ↦ ?_
  have hab := InternalGrading.tmul_mem_tensorProduct_ofDecomposition 𝒜 ℬ
    (h𝒜 _ (mem_coarsenGrading_of_mem _ ha)) (hℬ _ (mem_coarsenGrading_of_mem _ hb))
  -- The powers of `l_A` and `l_B` contribute `n φ_A(l_A) - n φ_B(l_B) = 0`.
  convert hab using 2
  simp only [MonoidHom.coprod_apply, map_mul, map_zpow, toAdd_mul, toAdd_zpow, hl, ← hg]
  ring

end LiftedGrading

namespace TypeDStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [DirectSum.Decomposition 𝒜]
  [DirectSum.Decomposition ℬ]

section TensorProduct

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S T : Type*} {ιA : S → A} {ιB : T → B} {X X' : Type*}
  [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq X']

/-- *Integer gradings of exterior tensor products.* Let the coefficients of a type $`D` structure
{lean}`N` over {lean}`A` have degree $`\operatorname{ind}(y) - \operatorname{ind}(x) + 1` for a
grading {lean}`𝒜`, those of a type $`D` structure {lean}`N'` over {lean}`B` degree
$`\operatorname{ind}'(y') - \operatorname{ind}'(x') + 1` for a grading {lean}`ℬ`, and let the
idempotents have degree zero. Then the coefficients $`\delta \otimes 1 + 1 \otimes \delta'` of the
type $`DD` structure $`N \otimes N'` have degree
$`\operatorname{ind}(y) + \operatorname{ind}'(y') - (\operatorname{ind}(x) + \operatorname{ind}'(x')) + 1`
in the tensor product of {lean}`𝒜` and {lean}`ℬ`: the generator $`(x, x')` gets the integer
$`\operatorname{ind}(x) + \operatorname{ind}'(x')`. -/
theorem tensorProductCoeff_mem_tensorProduct_piece (N : TypeDStructure dA ιA X)
    (N' : TypeDStructure dB ιB X') {ind : X → ℤ} {ind' : X' → ℤ}
    (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1))
    (hN' : ∀ x y, N'.coeff x y ∈ ℬ (ind' y - ind' x + 1)) (hιA : ∀ s, ιA s ∈ 𝒜 0)
    (hιB : ∀ t, ιB t ∈ ℬ 0) (p q : X × X') :
    tensorProductCoeff N N' p q ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition ℬ)).piece
        (ind q.1 + ind' q.2 - (ind p.1 + ind' p.2) + 1) := by
  obtain ⟨x, x'⟩ := p
  obtain ⟨y, y'⟩ := q
  rw [tensorProductCoeff_apply]
  refine add_mem ?_ ?_
  · -- `δ x y ⊗ ι` lives over the diagonal `x' = y'` of the second factor.
    split_ifs with h
    · subst h
      simpa using InternalGrading.tmul_mem_tensorProduct_ofDecomposition 𝒜 ℬ (hN x y)
        (hιB (N'.idem x'))
    · simp
  · -- `ι ⊗ δ' x' y'` lives over the diagonal `x = y` of the first factor.
    split_ifs with h
    · subst h
      simpa [add_sub_add_left_eq_sub] using
        InternalGrading.tmul_mem_tensorProduct_ofDecomposition 𝒜 ℬ (hιA (N.idem x)) (hN' x' y')
    · simp

end TensorProduct

end TypeDStructure

end TauCeti
