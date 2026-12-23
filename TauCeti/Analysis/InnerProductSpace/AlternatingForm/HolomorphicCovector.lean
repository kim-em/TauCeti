/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Complex
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.ComplexContraction.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.DualMetric
import scripts.DocRoles

set_option doc.verso true

/-!
# Gram products of $`(1,0)`-covectors

Let $`E` be a complex inner product space, regarded as a real inner product space with
$`\langle v, w\rangle_{\mathbb{R}} = \operatorname{Re} \langle v, w\rangle` and the orthogonal
complex structure $`J(v) = i v` ({name}`TauCeti.AlmostComplexStructure.ofComplexModule`). A
complex-linear functional $`\varphi` on $`E` is a complex-valued real one-form of type $`(1,0)`.
Complex-valued forms carry the Hermitian Gram product $`h` of the complexified exterior powers
({name}`TauCeti.complexAlternatingFormInner`), and complex-linear functionals carry the Hermitian
dual metric $`h^*` of the inner product of $`E` ({name}`InnerProductSpace.dualMetric`). In finite
dimension the two differ by a factor two:

$`h(\varphi, \psi) = 2 h^*(\varphi, \psi)`

({forward}`TauCeti.complexAlternatingFormInner_ofSubsingleton_toContinuousLinearMap`). Indeed for
$`\varphi = \langle a, \cdot\rangle` the real and imaginary parts of $`\varphi` are the real
covectors $`\langle a, \cdot\rangle_{\mathbb{R}}` and $`\langle i a, \cdot\rangle_{\mathbb{R}}`, and
each of them contributes $`h\cdot(\varphi, \psi)` once. For $`\varphi = dz = dx + i dy` on
$`\mathbb{C}` this is $`|dz|^2 = |dx|^2 + |dy|^2 = 2`.

In complex coordinates $`z_j` given by a basis $`b` of $`E`, with $`H` the Gram matrix of $`b` (the
matrix $`H_{kl} = h_T(\partial/\partial z_k, \partial/\partial z_l)` of the Hermitian metric), the
coordinate covectors $`dz_j`, the coordinate function {name}`Module.Basis.coord` of $`b` at $`j`
have Gram products $`h(dz_j, dz_k) = 2 (H^{-1})_{kj}`, in particular $`|dz_j|^2 = 2 (H^{-1})_{jj}`
({forward}`TauCeti.complexAlternatingFormInner_ofSubsingleton_coord`). The conjugate-linear Gram
dual of $`dz_j`, a complexified tangent vector, is
$`dz_j^\sharp = 2 \sum_k (H^{-1})_{kj} \partial/\partial z_k`, where
$`\partial/\partial z_k = (b_k - i J b_k) / 2` is the $`(1,0)`-part of $`b_k`
({forward}`TauCeti.tmulConj_baseChange_oneEquiv_complexAlternatingFormEquiv_symm_coord`). Where
$`H = I`, for instance for the standard metric of $`\mathbb{C}^n`, these read $`|dz_j|^2 = 2` and
$`dz_j^\sharp = 2 \partial/\partial z_j`.

Consequently a unitary $`(1,0)`-coframe $`\varphi`, orthonormal for $`h^*`, has Gram norms
$`\sqrt{2}`, and the forms $`\varphi_j / \sqrt{2}` are orthonormal for the Gram product
({forward}`TauCeti.complexAlternatingFormInner_inv_sqrt_two_smul_ofSubsingleton_toContinuousLinearMap`).
Read through the metric, the form $`\langle a, \cdot\rangle` is the complexified vector
$`a + i J a = 2 a^{0,1}`
({forward}`TauCeti.baseChange_oneEquiv_complexAlternatingFormEquiv_symm_innerₛₗ`). So exterior
multiplication $`e` and contraction $`i` by these vectors ({name}`TauCeti.complexWedgeLeft`,
{name}`TauCeti.complexContraction`) satisfy
$`e_{\varphi} i_{\psi} + i_{\psi} e_{\varphi} = 2 h^*(\psi, \varphi)` for
$`\varphi = \langle a, \cdot\rangle` and $`\psi = \langle c, \cdot\rangle`
({forward}`TauCeti.complexWedgeLeft_comp_complexContraction_add_two_smul_antiholomorphicPart`),
which is $`e_{\varphi_j} i_{\varphi_k} + i_{\varphi_k} e_{\varphi_j} = 2 \delta_{jk}` in a unitary
coframe, by
{forward}`TauCeti.complexWedgeLeft_comp_complexContraction_add_two_smul_antiholomorphicPart_of_orthonormal`.
These fix the normalizations of $`(1,0)`-coframes under which the principal symbol of the Dolbeault
Laplacian is $`\sigma(\Delta_{\bar\partial})(\xi) = \tfrac{1}{2} |\xi|^2 \operatorname{Id}`.

## Main results

* {forward}`TauCeti.complexAlternatingFormInner_ofSubsingleton_toContinuousLinearMap`:
  $`h(\varphi, \psi) = 2 h^*(\varphi, \psi)` for complex-linear functionals $`\varphi` and $`\psi`.
* {forward}`TauCeti.complexAlternatingFormInner_ofSubsingleton_coord`:
  $`h(dz_j, dz_k) = 2 (H^{-1})_{kj}`.
* {forward}`TauCeti.complexAlternatingFormInner_inv_sqrt_two_smul_ofSubsingleton_toContinuousLinearMap`:
  for a unitary $`(1,0)`-coframe $`\varphi`, the forms $`\varphi_j / \sqrt{2}` are Gram-orthonormal.
* {forward}`TauCeti.baseChange_oneEquiv_complexAlternatingFormEquiv_symm_innerₛₗ`: the complexified
  vector of the form $`\langle a, \cdot\rangle` is $`2 a^{0,1}`.
* {forward}`TauCeti.tmulConj_baseChange_oneEquiv_complexAlternatingFormEquiv_symm_coord`:
  $`dz_j^\sharp = 2 \sum_k (H^{-1})_{kj} \partial/\partial z_k`.
* {forward}`TauCeti.complexWedgeLeft_comp_complexContraction_add_two_smul_antiholomorphicPart`: the
  anticommutators $`e_{\varphi} i_{\psi} + i_{\psi} e_{\varphi} = 2 h^*(\psi, \varphi)`.
* {forward}`TauCeti.complexWedgeLeft_comp_complexContraction_add_two_smul_antiholomorphicPart_of_orthonormal`
  says that the anticommutators are $`2 \delta_{jk}` in a unitary coframe.

## References

* J.-P. Demailly, _Complex Analytic and Differential Geometry_, Chapter VI, §5 (the Hermitian
  structure of the exterior algebra of a Hermitian space).
* D. Huybrechts, _Complex Geometry: An Introduction_, Universitext, Springer, 2005, Section 1.2.
-/

public section

noncomputable section

open Complex InnerProductSpace Matrix Module
open TauCeti.AlmostComplexStructure (ofComplexModule)
open scoped TensorProduct ComplexConjugate

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace TauCeti

section FiniteDimensional

variable [FiniteDimensional ℂ E]

local instance instCompleteSpaceHolomorphicCovector : CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E

/-- The real part of the form $`\langle a, \cdot\rangle` is the real covector
$`\langle a, \cdot\rangle_{\mathbb{R}}`. -/
theorem reCLM_compContinuousAlternatingMap_innerₛₗ (a : E) :
    reCLM.compContinuousAlternatingMap (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
        (LinearMap.toContinuousLinearMap ((innerₛₗ ℂ a).restrictScalars ℝ))) =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (innerSL ℝ a) := by
  ext v
  simp [real_inner_eq_re_inner ℂ]

/-- The imaginary part of the form $`\langle a, \cdot\rangle` is the real covector
$`\langle i a, \cdot\rangle_{\mathbb{R}}`. -/
theorem imCLM_compContinuousAlternatingMap_innerₛₗ (a : E) :
    imCLM.compContinuousAlternatingMap (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
        (LinearMap.toContinuousLinearMap ((innerₛₗ ℂ a).restrictScalars ℝ))) =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (innerSL ℝ (I • a)) := by
  ext v
  simp [real_inner_eq_re_inner ℂ, inner_smul_left]

/-- *The Gram product of $`(1,0)`-forms is twice the dual metric*: for complex-linear functionals
{lean}`φ` and {lean}`ψ` on {lean}`E`, regarded as complex-valued real one-forms,
$`h(\varphi, \psi) = 2 h^*(\varphi, \psi)`, where $`h` is the Hermitian Gram product of
complex-valued forms and $`h^*` the Hermitian dual metric of {lean}`E`. -/
theorem complexAlternatingFormInner_ofSubsingleton_toContinuousLinearMap
    (φ ψ : Module.Dual ℂ E) :
    complexAlternatingFormInner E 1
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
          (LinearMap.toContinuousLinearMap (φ.restrictScalars ℝ)))
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
          (LinearMap.toContinuousLinearMap (ψ.restrictScalars ℝ))) =
      2 * dualMetric ℂ E φ ψ := by
  -- By Riesz duality, `φ = ⟪a, ·⟫` and `ψ = ⟪c, ·⟫`.
  obtain ⟨a, rfl, -⟩ := φ.existsUnique_innerₛₗ_eq
  obtain ⟨c, rfl, -⟩ := ψ.existsUnique_innerₛₗ_eq
  -- The real and imaginary parts of `⟪a, ·⟫` are `⟪a, ·⟫_ℝ` and `⟪i a, ·⟫_ℝ`.
  simp only [complexAlternatingFormInner_eq, reCLM_compContinuousAlternatingMap_innerₛₗ,
    imCLM_compContinuousAlternatingMap_innerₛₗ, alternatingFormInner_ofSubsingleton_innerSL,
    dualMetric_innerₛₗ]
  apply Complex.ext <;> simp [real_inner_eq_re_inner ℂ, inner_smul_left, inner_smul_right] <;> ring

/-- *The Gram products of coordinate covectors*: for complex coordinates given by a basis {lean}`b`
of {lean}`E`, with Gram matrix $`H`, the coordinate covectors $`dz_j`, the coordinate function
{name}`Module.Basis.coord` of $`b` at $`j` satisfy $`h(dz_j, dz_k) = 2 (H^{-1})_{kj}`; in particular
$`|dz_j|^2 = 2 (H^{-1})_{jj}`. -/
theorem complexAlternatingFormInner_ofSubsingleton_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (j k : ι) :
    complexAlternatingFormInner E 1
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
          (LinearMap.toContinuousLinearMap ((b.coord j).restrictScalars ℝ)))
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
          (LinearMap.toContinuousLinearMap ((b.coord k).restrictScalars ℝ))) =
      2 * (gram ℂ b)⁻¹ k j := by
  rw [complexAlternatingFormInner_ofSubsingleton_toContinuousLinearMap, dualMetric_coord]

/-- *Unitary $`(1,0)`-coframes have Gram norm $`\sqrt{2}`*: if the complex-linear functionals
{lean}`φ i` are orthonormal for the dual metric $`h^*`, then the forms $`\varphi i / \sqrt{2}` are
orthonormal for the Gram product of complex-valued forms. -/
theorem complexAlternatingFormInner_inv_sqrt_two_smul_ofSubsingleton_toContinuousLinearMap
    {ι : Type*} [DecidableEq ι] {φ : ι → Module.Dual ℂ E}
    (hφ : ∀ i j, dualMetric ℂ E (φ i) (φ j) = if i = j then 1 else 0) (i j : ι) :
    complexAlternatingFormInner E 1
        ((√2)⁻¹ • ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
          (LinearMap.toContinuousLinearMap ((φ i).restrictScalars ℝ)))
        ((√2)⁻¹ • ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
          (LinearMap.toContinuousLinearMap ((φ j).restrictScalars ℝ))) =
      if i = j then 1 else 0 := by
  have hsmul (x : E [⋀^Fin 1]→L[ℝ] ℂ) : (√2)⁻¹ • x = (((√2)⁻¹ : ℝ) : ℂ) • x := by
    ext v
    simp
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  rw [hsmul, hsmul, LinearMap.map_smulₛₗ₂, LinearMap.map_smul,
    complexAlternatingFormInner_ofSubsingleton_toContinuousLinearMap, hφ]
  simp only [smul_eq_mul, conj_ofReal]
  split_ifs
  · simp [← mul_assoc, ← sq, h2]
  · simp

/-- *The vector of a $`(1,0)`-covector*: under the identification of complex-valued one-forms with
complexified vectors ({name}`TauCeti.complexAlternatingFormEquiv`, followed by
$`\bigwedge^1 E \simeq E`), the form $`\langle a, \cdot\rangle` is $`a + i J a = 2 a^{0,1}`, twice
the $`(0,1)`-part of {lean}`a`. -/
theorem baseChange_oneEquiv_complexAlternatingFormEquiv_symm_innerₛₗ (a : E) :
    (exteriorPower.oneEquiv ℝ E).toLinearMap.baseChange ℂ
        ((complexAlternatingFormEquiv E 1).symm
          (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
            (LinearMap.toContinuousLinearMap ((innerₛₗ ℂ a).restrictScalars ℝ)))) =
      (2 : ℂ) • (ofComplexModule E).antiholomorphicPart a := by
  simp only [complexAlternatingFormEquiv_symm_apply, reCLM_compContinuousAlternatingMap_innerₛₗ,
    imCLM_compContinuousAlternatingMap_innerₛₗ,
    ofSubsingleton_innerSL_eq_alternatingFormEquiv_ιMulti, LinearEquiv.symm_apply_apply,
    AlmostComplexStructure.antiholomorphicPart_apply, map_add, LinearMap.baseChange_tmul,
    LinearEquiv.coe_toLinearMap,
    exteriorPower.oneEquiv_ιMulti, AlmostComplexStructure.ofComplexModule_apply,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_smul]
  norm_num

/-- *The Gram dual of a coordinate covector*: for complex coordinates given by a basis {lean}`b` of
{lean}`E`, with Gram matrix $`H`, the conjugate-linear Gram dual of $`dz_j`
(that is, {lean}`b.coord j`), the conjugate {name}`TauCeti.tmulConj` of its complexified vector, is
$`dz_j^\sharp = 2 \sum_k (H^{-1})_{kj} \partial/\partial z_k`, where
$`\partial/\partial z_k = (b_k - i J b_k) / 2` is the $`(1,0)`-part of $`b_k`. -/
theorem tmulConj_baseChange_oneEquiv_complexAlternatingFormEquiv_symm_coord {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E) (j : ι) :
    tmulConj E ((exteriorPower.oneEquiv ℝ E).toLinearMap.baseChange ℂ
        ((complexAlternatingFormEquiv E 1).symm
          (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
            (LinearMap.toContinuousLinearMap ((b.coord j).restrictScalars ℝ))))) =
      (2 : ℂ) • ∑ k, (gram ℂ b)⁻¹ k j • (ofComplexModule E).holomorphicPart (b k) := by
  -- `dzⱼ = ⟪aⱼ, ·⟫` for `aⱼ = ∑ₖ (H⁻¹)ₖⱼ bₖ`.
  have hcoord : b.coord j = innerₛₗ ℂ (∑ k, (gram ℂ b)⁻¹ k j • b k) := by
    ext v
    rw [← toDual_symm_coord, innerₛₗ_apply_apply, toDual_symm_apply,
      LinearMap.coe_toContinuousLinearMap']
  rw [hcoord, baseChange_oneEquiv_complexAlternatingFormEquiv_symm_innerₛₗ, map_smulₛₗ,
    AlmostComplexStructure.tmulConj_antiholomorphicPart, map_sum]
  simp [AlmostComplexStructure.holomorphicPart_ofComplexModule_smul, map_ofNat]

end FiniteDimensional

section Anticommutator

/-- *Anticommutators of $`(1,0)`-covectors*: exterior multiplication by the vector $`2 a^{0,1}` of
the form $`\varphi = \langle a, \cdot\rangle` and contraction by the vector $`2 c^{0,1}` of
$`\psi = \langle c, \cdot\rangle` anticommute to $`2 h^*(\psi, \varphi) = 2 \langle a, c\rangle`. -/
theorem complexWedgeLeft_comp_complexContraction_add_two_smul_antiholomorphicPart (n : ℕ)
    (a c : E) :
    complexWedgeLeft n ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart a) ∘ₗ
          complexContraction n ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart c) +
        complexContraction (n + 1) ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart c) ∘ₗ
          complexWedgeLeft (n + 1) ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart a) =
      (2 * ⟪a, c⟫_ℂ) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add, LinearMap.map_smulₛₗ₂, LinearMap.map_smul,
    (ofComplexModule E).sesqComplexification_antiholomorphicPart_antiholomorphicPart
      (g := innerₗ E) (fun v w ↦ by simp [real_inner_eq_re_inner ℂ, inner_smul_left,
        inner_smul_right])]
  congr 1
  apply Complex.ext <;>
    simp [real_inner_eq_re_inner ℂ, inner_smul_right, map_ofNat, inner_im_symm c a,
      inner_re_symm c a]

/-- *The anticommutators in a unitary coframe*: for an orthonormal family {lean}`u` of {lean}`E`,
the dual unitary $`(1,0)`-coframe $`\varphi_j = \langle u_j, \cdot\rangle` has vectors
$`\theta_j = 2 u_j^{0,1}`, and
$`e_{\theta_j} i_{\theta_k} + i_{\theta_k} e_{\theta_j} = 2 \delta_{jk}`. -/
theorem complexWedgeLeft_comp_complexContraction_add_two_smul_antiholomorphicPart_of_orthonormal
    {ι : Type*} [DecidableEq ι] {u : ι → E} (hu : Orthonormal ℂ u) (n : ℕ) (j k : ι) :
    complexWedgeLeft n ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart (u j)) ∘ₗ
          complexContraction n ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart (u k)) +
        complexContraction (n + 1) ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart (u k)) ∘ₗ
          complexWedgeLeft (n + 1) ((2 : ℂ) • (ofComplexModule E).antiholomorphicPart (u j)) =
      (if j = k then 2 else 0 : ℂ) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add_two_smul_antiholomorphicPart,
    orthonormal_iff_ite.1 hu]
  split_ifs <;> simp

end Anticommutator

end TauCeti
