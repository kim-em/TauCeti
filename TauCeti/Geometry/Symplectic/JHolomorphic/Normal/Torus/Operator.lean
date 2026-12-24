/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Exponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Fredholm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Regularity
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.PhaseFrame
import TauCeti.Geometry.Manifold.ContMDiff.LineMap
import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Quotient
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal operator of a torus on the trivial line and its Fredholm realization

Let $`C = \mathbb{C} / \Lambda` be a torus, for a discrete subgroup $`\Lambda` of $`\mathbb{C}`,
with its complex structure as a quotient manifold. In Taubes's count of pseudoholomorphic curves, an
embedded square-zero torus is labelled by its normal Cauchy–Riemann operator twisted by each of its
four real flat sign lines ({name}`TauCeti.signTwisted`, {name}`TauCeti.cauchyRiemannKernel`). In the
phase frame of a sign character each twisted operator becomes an operator
$`\bar\partial + \nu + \mu \operatorname{conj}` on $`\Lambda`-periodic maps
({name}`TauCeti.phaseKernelEquiv`), that is on sections of the trivial line over $`C`. This file
builds that operator on $`C` and its Fredholm realization.

*The operator.* For coefficients $`\nu \mu : C \to \mathbb{C}`,
{forward_lean (ns := TauCeti)}`torusCauchyRiemannOperator Λ ν μ` sends a function
$`\sigma : C \to \mathbb{C}`, a section of the trivial line $`C \times \mathbb{C}`, to the
$`(0,1)`-form

$`D \sigma = \bar\partial \sigma + (\nu \sigma + \mu \operatorname{conj}(\sigma)) \, d\bar z`,

where $`\bar\partial` is {name}`TauCeti.SmoothAlmostComplexStructure.dbarFunction` for the complex
structure of $`C`, and $`d\bar z` $`=` {forward_lean (ns := TauCeti)}`torusConjForm Λ x`
$`: v \mapsto \operatorname{conj}(v)` on every tangent space $`\mathbb{C}`. It is a real
Cauchy–Riemann operator in the sense of McDuff–Salamon, Definition C.1.5
({forward}`TauCeti.isRealCauchyRiemannOperator_torusCauchyRiemannOperator`), and for smooth
coefficients it is smooth
({forward}`TauCeti.contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator`): the tangent bundle
of $`C` is trivial, with $`d\bar z` a smooth one-form
({name}`AddSubgroup.contMDiffAt_oneForm_quotient_iff`).

*On the plane.* At the class of $`z \in \mathbb{C}`, $`D \sigma` is
$`(\bar\partial v + \nu v + \mu \operatorname{conj}(v))(z) \, d\bar z` for the lift
$`v = \sigma \circ (\uparrow)` ({forward}`TauCeti.torusCauchyRiemannOperator_quotientMk_apply`), so
$`\sigma` is a differentiable solution of $`D \sigma = 0` exactly when $`v` lies in the kernel
{name}`TauCeti.cauchyRiemannKernel` for the lifted coefficients
({forward}`TauCeti.comp_quotientMk_mem_cauchyRiemannKernel_iff`); lifts are $`\Lambda`-periodic
({name}`TauCeti.comp_quotientMk_mem_signTwisted_zero`). For constant coefficients $`\alpha`,
$`\beta`, the operator sends a constant $`c` to the constant form
$`(\alpha c + \beta \operatorname{conj}(c)) \, d\bar z`
({forward}`TauCeti.torusCauchyRiemannOperator_const`).

*The realization.* Given a finite bundle atlas of the trivial line, which exists when $`C` is
compact ({name}`TauCeti.FiniteBundleAtlas.nonempty`), for instance when $`\Lambda` is a full lattice
({name}`QuotientAddGroup.instCompactSpaceOfIsZLattice`), and smooth coefficients,
{forward}`TauCeti.torusCauchyRiemannSobolevL` is the realization
$`W^{1,p}(C, \mathbb{C}) \to L^p(C, \Lambda^{0,1})` of $`D`. For $`1 < p < \infty`:

* with zero coefficients it is the realization of $`\bar\partial` on functions
  ({forward}`TauCeti.torusCauchyRiemannSobolevL_zero_eq_sobolevL_dbarFunction`);
* it is Fredholm ({forward}`TauCeti.isFredholm_torusCauchyRiemannSobolevL`), and its index does not
  depend on the coefficients ({forward}`TauCeti.index_torusCauchyRiemannSobolevL_eq`);
* it is affine in the coefficients: for real $`t` the realization with coefficients
  $`\nu + t (\nu' - \nu)` and $`\mu + t (\mu' - \mu)` is the point at $`t` of the segment between
  the realizations with coefficients $`\nu, \mu` and $`\nu', \mu'`
  ({forward}`TauCeti.torusCauchyRiemannSobolevL_add_smul_sub`), and in particular the realization
  with coefficient $`t \mu` is the point at $`t` of the segment from the realization with $`\mu = 0`
  to that with $`\mu` ({forward}`TauCeti.torusCauchyRiemannSobolevL_ofReal_mul`);
* for $`p \le p'` it commutes with lowering the exponent
  ({name}`TauCeti.IsRealCauchyRiemannOperator.sobolevL_ofExponentLEL`), and a $`W^{1,p}` section
  with image in $`L^{p'}` is a $`W^{1,p'}` section
  ({name}`TauCeti.IsRealCauchyRiemannOperator.exists_ofExponentLEL_eq_of_sobolevL_eq`);
* its kernel embeds into the $`\Lambda`-periodic solutions of
  $`\bar\partial v + \nu v + \mu \operatorname{conj}(v) = 0` on $`\mathbb{C}` by lifting
  ({forward}`TauCeti.kerTorusCauchyRiemannSobolevLLift`,
  {forward}`TauCeti.kerTorusCauchyRiemannSobolevLLift_injective`), with image exactly the $`C^1`
  periodic solutions ({forward}`TauCeti.mem_range_kerTorusCauchyRiemannSobolevLLift_iff`), so that
  lifting identifies it with the $`C^1` periodic solutions
  ({forward}`TauCeti.kerTorusCauchyRiemannSobolevLEquiv`) and, in the phase frame of a sign
  character $`\chi`, with the $`C^1` solutions twisted by $`\chi`
  ({forward}`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwisted`); on a cover
  $`\mathbb{C} / \Lambda'`, with $`\Lambda'` the image of a subgroup $`H` of $`\Lambda`, the kernel
  of the operator twisted by a sign character of $`H` is likewise the space of $`C^1` solutions
  twisted along $`H` ({forward}`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict`);
* its kernel is finite-dimensional for every $`p > 1`, being that of the Fredholm realization at
  $`p = 2` ({forward}`TauCeti.finiteDimensional_ker_torusCauchyRiemannSobolevL`);
* hence it is injective when there is no nonzero periodic solution
  ({forward}`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot`), and, in the phase frame of a sign
  character $`\chi`, when the normal operator has no nonzero solution twisted by $`\chi`
  ({forward}`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_of_signTwisted`).

The index itself is $`0`, by the Riemann–Roch theorem for the trivial line over a torus, for every
full lattice
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Index")}`TauCeti.index_torusCauchyRiemannSobolevL_eq_zero`
in {module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Index`); the determinant
lines of these realizations are not computed here. For the square torus, modelled as the product of
two circles, the kernel and cokernel of $`\bar\partial` on smooth sections are computed by Fourier
series in
{name (scope := "TauCeti.Analysis.Fourier.Torus.CauchyRiemannOperator")}`TauCeti.UnitAddTorus.finrank_ker_sub_finrank_cokernel_cauchyRiemannOperatorₗ`.

## Main definitions

* {forward}`TauCeti.torusCauchyRiemannOperator`: the operator
  $`\bar\partial + \nu + \mu \operatorname{conj}` on functions on $`\mathbb{C} / \Lambda`.
* {forward}`TauCeti.torusCauchyRiemannSobolevL`: its realization $`W^{1,p} \to L^p`.
* {forward}`TauCeti.kerTorusCauchyRiemannSobolevLLift`: the kernel of the realization, lifted to
  periodic solutions on $`\mathbb{C}`.
* {forward}`TauCeti.kerTorusCauchyRiemannSobolevLEquiv`,
  {forward}`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwisted`: the kernel of a realization as a
  space of $`C^1` periodic, respectively twisted, solutions on the plane.
* {forward}`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict`: the kernel of a
  twisted operator on a cover as twisted $`C^1` solutions on the plane.

## Main results

* {forward}`TauCeti.isRealCauchyRiemannOperator_torusCauchyRiemannOperator`,
  {forward}`TauCeti.contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator`: it is a smooth real
  Cauchy–Riemann operator.
* {forward}`TauCeti.isFredholm_torusCauchyRiemannSobolevL`: the realization is Fredholm.
* {forward}`TauCeti.finiteDimensional_ker_torusCauchyRiemannSobolevL`: its kernel is
  finite-dimensional for every $`p > 1`.
* {forward}`TauCeti.mem_range_kerTorusCauchyRiemannSobolevLLift_iff`: its kernel is the space of
  $`C^1` periodic solutions.
* {forward}`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_of_signTwisted`: nondegeneracy of a
  twisted normal operator makes the realization of its periodic operator injective.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  *44* (1996), 818–893.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix C.1 (real Cauchy–Riemann operators) and Theorem C.1.10.
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

open SmoothAlmostComplexStructure ComplexConjugate

variable (Λ) in
/-- The one-form $`d\bar z : v \mapsto \operatorname{conj}(v)` on the tangent space $`\mathbb{C}` of
$`\mathbb{C} / \Lambda` at {lean}`x`. -/
def torusConjForm (x : ℂ ⧸ Λ) : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp]
theorem torusConjForm_apply (x : ℂ ⧸ Λ) (v : ℂ) : torusConjForm Λ x v = conj v :=
  (rfl)

variable (Λ) in
/-- The *normal Cauchy–Riemann operator of a torus on the trivial line*: for coefficients
$`\nu \mu : \mathbb{C} / \Lambda \to \mathbb{C}`, the operator

$`D \sigma = \bar\partial \sigma + (\nu \sigma + \mu \operatorname{conj}(\sigma)) \, d\bar z`

on functions $`\sigma : \mathbb{C} / \Lambda \to \mathbb{C}`, the sections of the trivial line
$`(\mathbb{C} / \Lambda) \times \mathbb{C}`. Here $`\bar\partial` is
{name}`TauCeti.SmoothAlmostComplexStructure.dbarFunction` for the complex structure of
$`\mathbb{C} / \Lambda`, and $`d\bar z` is the one-form $`v \mapsto \operatorname{conj}(v)` on every
tangent space $`\mathbb{C}`. -/
def torusCauchyRiemannOperator (ν μ : ℂ ⧸ Λ → ℂ) (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ) :
    TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ :=
  (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction σ x +
    (ν x * σ x + μ x * conj (σ x)) • torusConjForm Λ x

variable {ν μ : ℂ ⧸ Λ → ℂ}

theorem torusCauchyRiemannOperator_apply (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ) (v : ℂ) :
    torusCauchyRiemannOperator Λ ν μ σ x v =
      (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction σ x v +
        (ν x * σ x + μ x * conj (σ x)) * conj v :=
  (rfl)

/-- On a constant function {lean}`c`, the operator $`\bar\partial + \nu + \mu \operatorname{conj}`
is its zeroth-order term $`(\nu c + \mu \operatorname{conj}(c)) \, d\bar z`; on the tangent vector
$`1` it is $`\nu c + \mu \operatorname{conj}(c)`. -/
theorem torusCauchyRiemannOperator_const_apply_one (c : ℂ) (x : ℂ ⧸ Λ) :
    torusCauchyRiemannOperator Λ ν μ (fun _ ↦ c) x (1 : ℂ) = ν x * c + μ x * conj c := by
  rw [torusCauchyRiemannOperator_apply, dbarFunction_const_apply _ c x (1 : ℂ), zero_add, map_one,
    mul_one]

variable (Λ ν μ) in
/-- The zeroth-order term $`\xi \mapsto (\nu \xi + \mu \operatorname{conj}(\xi)) \, d\bar z` of
{name}`torusCauchyRiemannOperator`. -/
private def zeroOrder (x : ℂ ⧸ Λ) : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.lsmul ℝ ℂ).flip (Complex.conjCLE : ℂ →L[ℝ] ℂ)).comp
    (ν x • ContinuousLinearMap.id ℝ ℂ + μ x • (Complex.conjCLE : ℂ →L[ℝ] ℂ))

omit [DiscreteTopology Λ] in
private theorem zeroOrder_apply (x : ℂ ⧸ Λ) (ξ v : ℂ) :
    zeroOrder Λ ν μ x ξ v = (ν x * ξ + μ x * conj ξ) * conj v := by
  simp [zeroOrder]
  ring

omit [DiscreteTopology Λ] in
/-- {lean}`zeroOrder Λ ν μ x ξ` is $`(\nu(x) \xi + \mu(x) \operatorname{conj}(\xi)) \cdot d\bar z`,
with $`d\bar z = \operatorname{conj}`. -/
private theorem zeroOrder_eq_smul (x : ℂ ⧸ Λ) (ξ : ℂ) :
    zeroOrder Λ ν μ x ξ = (ν x * ξ + μ x * conj ξ) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  ext v
  rw [zeroOrder_apply, smul_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    smul_eq_mul]

variable (ν μ) in
/-- {name}`torusCauchyRiemannOperator` is a *real Cauchy–Riemann operator* on the trivial line over
$`\mathbb{C} / \Lambda`: $`\bar\partial` is one, and
$`(\nu \sigma + \mu \operatorname{conj}(\sigma)) \, d\bar z` is a real-linear zeroth-order term with
values in $`(0,1)`-forms. -/
theorem isRealCauchyRiemannOperator_torusCauchyRiemannOperator :
    IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ (ℂ ⧸ Λ)) (V := Trivial (ℂ ⧸ Λ) ℂ)
      (torusCauchyRiemannOperator Λ ν μ) := by
  have h := (ofComplexManifold ℂ (ℂ ⧸ Λ)).isRealCauchyRiemannOperator_dbarFunction.add_zeroOrder
    (V := Trivial (ℂ ⧸ Λ) ℂ) (fun x ↦ zeroOrder Λ ν μ x) fun x ξ ↦ isZeroOneForm_iff.2 fun v ↦ ?_
  · -- `h` is the claim: its zeroth-order term is `(ν σ + μ conj σ) • dzbar`, with `dzbar` the
    -- form `torusConjForm Λ x = Complex.conjCLE` on the tangent space `ℂ`.
    convert h using 3
    exact congrArg (_ + ·) (zeroOrder_eq_smul _ _).symm
  · -- The tangent space `TangentSpace 𝓘(ℝ, ℂ) x` is `ℂ` by definition; restate `v` as a complex
    -- number to evaluate `zeroOrder`, whose type uses the instances of `ℂ`.
    obtain ⟨w, rfl⟩ : ∃ w : ℂ, w = v := ⟨v, rfl⟩
    have hJ : (ofComplexManifold ℂ (ℂ ⧸ Λ)).toEndomorphism x w = Complex.I * w :=
      ofComplexManifold_apply x w
    beta_reduce
    rw [hJ]
    -- Read the goal with the instances of `ℂ`, so that `zeroOrder_apply` rewrites it.
    change zeroOrder Λ ν μ x ξ (Complex.I * w) = -(Complex.I * zeroOrder Λ ν μ x ξ w)
    rw [zeroOrder_apply, zeroOrder_apply]
    simp only [map_mul, Complex.conj_I]
    ring

/-- For $`C^n` coefficients, $`n \le \infty`, {name}`torusCauchyRiemannOperator` is *$`C^n`*: it
sends $`C^{n + 1}` functions to $`C^n` sections of
$`\operatorname{Hom}(T(\mathbb{C} / \Lambda), \mathbb{C})`. -/
theorem contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω))
    (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n μ) :
    ContMDiffCovariantDerivativeOn ℂ n (V := Trivial (ℂ ⧸ Λ) ℂ)
      (torusCauchyRiemannOperator Λ ν μ) univ where
  contMDiff {σ} hσ := by
    have hd := ((ofComplexManifold ℂ (ℂ ⧸ Λ)).contMDiffCovariantDerivativeOn_dbarFunction
      (F := ℂ) hn).contMDiff hσ
    rw [contMDiffOn_univ] at hσ hd ⊢
    have hσ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n σ :=
      (Trivial.contMDiff_mk_iff.1 hσ).2.of_le le_self_add
    have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n fun x ↦ ν x * σ x + μ x * conj (σ x) :=
      (contDiff_mul.comp_contMDiff (hν.prodMk_space hσ')).add (contDiff_mul.comp_contMDiff
        (hμ.prodMk_space ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contMDiff hσ')))
    have hz : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) n fun x ↦
        TotalSpace.mk' (ℂ →L[ℝ] ℂ)
          (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ y) x
          ((ν x * σ x + μ x * conj (σ x)) • torusConjForm Λ x) := fun x ↦
      AddSubgroup.contMDiffAt_oneForm_quotient_iff.2
        ((((ContinuousLinearMap.lsmul ℝ ℂ).flip
          (Complex.conjCLE : ℂ →L[ℝ] ℂ)).contDiff.comp_contMDiff hf) x)
    exact hd.add_section hz

/-- *The operator read on the cover.* At the class of {lean}`z`, the value of
{name}`torusCauchyRiemannOperator` on {lean}`σ` is that of
$`\bar\partial + \nu + \mu \operatorname{conj}` on the lift $`\sigma \circ (\uparrow)` at {lean}`z`,
times $`d\bar z`. -/
theorem torusCauchyRiemannOperator_quotientMk_apply (σ : ℂ ⧸ Λ → ℂ) (z v : ℂ) :
    torusCauchyRiemannOperator Λ ν μ σ z v =
      (conjWirtingerDeriv (fun w : ℂ ↦ σ w) z 1 + ν z * σ z + μ z * conj (σ z)) * conj v := by
  rw [torusCauchyRiemannOperator_apply, dbarFunction_ofComplexManifold_quotientMk_apply,
    conjWirtingerDeriv_apply_eq_conj_smul_apply_one, smul_eq_mul]
  ring

/-- *The operator on a constant.* For constant coefficients {lean}`α`, {lean}`β`, the value of
{name}`torusCauchyRiemannOperator` on the constant function {lean}`c` is the constant form
$`(\alpha c + \beta \operatorname{conj}(c)) \, d\bar z`. -/
@[simp]
theorem torusCauchyRiemannOperator_const (α β c : ℂ) (x : ℂ ⧸ Λ) (v : ℂ) :
    torusCauchyRiemannOperator Λ (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ c) x v =
      (α * c + β * conj c) * conj v := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [torusCauchyRiemannOperator_quotientMk_apply]
  simp

/-- A function on $`\mathbb{C} / \Lambda` is real differentiable exactly when its lift to
$`\mathbb{C}` is. -/
theorem differentiable_comp_quotientMk_iff {σ : ℂ ⧸ Λ → ℂ} :
    Differentiable ℝ (fun z : ℂ ↦ σ z) ↔ MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ := by
  rw [← mdifferentiable_iff_differentiable]
  exact (Λ.mdifferentiable_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ∞) (by simp) σ).symm

/-- *Solutions on the torus are periodic solutions on the plane.* A function {lean}`σ` on
$`\mathbb{C} / \Lambda` is real differentiable with {lean}`torusCauchyRiemannOperator Λ ν μ σ = 0`
exactly when its lift $`\sigma \circ (\uparrow)` solves
$`\bar\partial v + \nu v + \mu \operatorname{conj}(v) = 0` on $`\mathbb{C}` for the lifted
coefficients. -/
theorem comp_quotientMk_mem_cauchyRiemannKernel_iff {σ : ℂ ⧸ Λ → ℂ} :
    (fun z : ℂ ↦ σ z) ∈ cauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) ↔
      MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ ∧ ∀ x, torusCauchyRiemannOperator Λ ν μ σ x = 0 := by
  rw [mem_cauchyRiemannKernel, differentiable_comp_quotientMk_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h z ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ContinuousLinearMap.ext fun v ↦
      (torusCauchyRiemannOperator_quotientMk_apply σ z v).trans ?_
    rw [h z, zero_mul, zero_apply]
  · have h1 : (conjWirtingerDeriv (fun z : ℂ ↦ σ z) z 1 + ν z * σ z + μ z * conj (σ z)) *
        conj 1 = 0 :=
      (torusCauchyRiemannOperator_quotientMk_apply (ν := ν) (μ := μ) σ z 1).symm.trans
        (by rw [h z]; exact zero_apply _)
    simpa using h1

/-! ### The Sobolev realization -/

section Sobolev

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The *realization*
$`W^{1,p}(\mathbb{C} / \Lambda, \mathbb{C}) \to L^p(\mathbb{C} / \Lambda, \Lambda^{0,1})` of the
normal operator $`\bar\partial + \nu + \mu \operatorname{conj}` of a torus on the trivial line, for
smooth coefficients, through a finite bundle atlas {lean}`A` of the trivial line
({name}`TauCeti.IsRealCauchyRiemannOperator.sobolevL`). Such an atlas exists when
$`\mathbb{C} / \Lambda` is compact ({name}`TauCeti.FiniteBundleAtlas.nonempty`), for instance when
{lean}`Λ` is a full lattice ({name}`QuotientAddGroup.instCompactSpaceOfIsZLattice`). -/
def torusCauchyRiemannSobolevL :
    SobolevSection A volume p 1 →L[ℝ] zeroOneSobolevSections A volume p 0 :=
  (isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν μ).sobolevL A
    (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν hμ) volume p

/-- The realization is the generic realization
{name}`TauCeti.IsRealCauchyRiemannOperator.sobolevL` of the normal operator of the torus. -/
theorem torusCauchyRiemannSobolevL_def :
    torusCauchyRiemannSobolevL A hν hμ p =
      (isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν μ).sobolevL A
        (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν hμ) volume p :=
  (rfl)

/-- *The realization on $`C^1` sections.* The realization sends the Sobolev section of a $`C^1`
section {lean}`σ` to the $`(0,1)`-form represented by the normal operator applied to {lean}`σ`. -/
theorem represents_torusCauchyRiemannSobolevL_ofContMDiffSection
    (σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯) :
    ((torusCauchyRiemannSobolevL A hν hμ p (SobolevSection.ofContMDiffSection A volume p 1 σ) :
      SobolevSection A.tangentHom volume p 0)).Represents (torusCauchyRiemannOperator Λ ν μ σ) :=
  fun i ↦ by
    rw [torusCauchyRiemannSobolevL_def]
    exact (FiniteBundleAtlas.ae_image_tangentHom_iff A volume i).2
      (IsRealCauchyRiemannOperator.chartValueL_sobolevL_ofContMDiffSection_ae A _ _ volume p σ i)

/-- With both coefficients zero, the realization on any finite atlas is the realization of the
canonical Dolbeault operator $`\bar\partial` on functions
({name}`TauCeti.SmoothAlmostComplexStructure.dbarFunction`), at every exponent. -/
theorem torusCauchyRiemannSobolevL_zero_eq_sobolevL_dbarFunction :
    torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const p =
    ((ofComplexManifold ℂ (ℂ ⧸ Λ)).isRealCauchyRiemannOperator_dbarFunction (F := ℂ)).sobolevL A
      ((ofComplexManifold ℂ (ℂ ⧸ Λ)).contMDiffCovariantDerivativeOn_dbarFunction (F := ℂ) le_rfl)
      volume p := by
  rw [torusCauchyRiemannSobolevL_def]
  refine IsRealCauchyRiemannOperator.sobolevL_congr_of_eq A _ _ volume p _ _ ?_
  funext σ x
  refine ContinuousLinearMap.ext fun v ↦
    (torusCauchyRiemannOperator_apply (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) σ x (v : ℂ)).trans ?_
  simp only [zero_mul, add_zero]

/-- *The normal operator of a torus is Fredholm* on $`W^{1,p}`, $`1 < p < \infty`
({name}`TauCeti.IsRealCauchyRiemannOperator.isFredholm_sobolevL`). -/
theorem isFredholm_torusCauchyRiemannSobolevL (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν hμ p).IsFredholm := by
  rw [torusCauchyRiemannSobolevL_def]
  exact IsRealCauchyRiemannOperator.isFredholm_sobolevL A _ _ hp hp_top

/-- *The index does not depend on the coefficients*: any two pairs of smooth coefficients give
realizations of the same index ({name}`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq`). -/
theorem index_torusCauchyRiemannSobolevL_eq {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν' hμ' p).index =
      (torusCauchyRiemannSobolevL A hν hμ p).index := by
  rw [torusCauchyRiemannSobolevL_def, torusCauchyRiemannSobolevL_def]
  exact IsRealCauchyRiemannOperator.index_sobolevL_eq A _ _ _ _ hp hp_top

/-- Realizations of normal operators with equal coefficients agree, whichever proofs of
smoothness of the coefficients they are built from. -/
theorem torusCauchyRiemannSobolevL_congr {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (hνν' : ν = ν')
    (hμμ' : μ = μ') :
    torusCauchyRiemannSobolevL A hν hμ p = torusCauchyRiemannSobolevL A hν' hμ' p := by
  subst hνν' hμμ'
  rfl

/-- *Segments between two normal operators.* For real {lean}`t`, the realization of the normal
operator with coefficients $`\nu + t (\nu' - \nu)` and $`\mu + t (\mu' - \mu)` is the point at
{lean}`t` of the segment from the realization with coefficients {lean}`ν`, {lean}`μ` to that with
coefficients {lean}`ν'`, {lean}`μ'`
({name}`TauCeti.IsRealCauchyRiemannOperator.sobolevL_eq_add_smul_sub`). -/
theorem torusCauchyRiemannSobolevL_add_smul_sub {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (t : ℝ)
    (hνt : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ ν x + t * (ν' x - ν x))
    (hμt : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ μ x + t * (μ' x - μ x)) :
    torusCauchyRiemannSobolevL A hνt hμt p =
      torusCauchyRiemannSobolevL A hν hμ p +
        t • (torusCauchyRiemannSobolevL A hν' hμ' p - torusCauchyRiemannSobolevL A hν hμ p) := by
  simp only [torusCauchyRiemannSobolevL_def]
  refine IsRealCauchyRiemannOperator.sobolevL_eq_add_smul_sub A _ _ volume p _ _ _ _ t
    fun σ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_apply, smul_apply, sub_apply,
    Complex.real_smul]
  rw [torusCauchyRiemannOperator_apply σ x v, torusCauchyRiemannOperator_apply σ x v,
    torusCauchyRiemannOperator_apply σ x v]
  ring

/-- *Segments of normal operators.* For real {lean}`t`, the realization of
$`\bar\partial + \nu + t \mu \operatorname{conj}` is the point at {lean}`t` of the segment from the
realization of $`\bar\partial + \nu` to that of $`\bar\partial + \nu + \mu \operatorname{conj}`
({name}`TauCeti.torusCauchyRiemannSobolevL_add_smul_sub`). -/
theorem torusCauchyRiemannSobolevL_ofReal_mul (t : ℝ) :
    torusCauchyRiemannSobolevL A hν (μ := fun x ↦ (t : ℂ) * μ x)
        ((contDiff_const.mul contDiff_id).contMDiff.comp hμ) p =
      torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p +
        t • (torusCauchyRiemannSobolevL A hν hμ p -
          torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p) := by
  have h := torusCauchyRiemannSobolevL_add_smul_sub A hν (μ := fun _ ↦ 0) contMDiff_const p hν hμ t
    (hν.add_mul_sub hν t) (contMDiff_const.add_mul_sub hμ t)
  simp only [sub_self, mul_zero, add_zero, zero_add, sub_zero] at h
  exact h

variable {p}

/-- The lift to $`\mathbb{C}` of a $`C^1` section whose Sobolev section lies in the kernel of the
realization: a periodic solution of $`\bar\partial v + \nu v + \mu \operatorname{conj}(v) = 0`. -/
private def liftKer (hp : 1 < p) :
    ((torusCauchyRiemannSobolevL A hν hμ p).ker.comap
        (SobolevSection.ofContMDiffSection A volume p 1)) →ₗ[ℝ]
      ↥(signTwisted ℝ Λ.subtype 0 ⊓
        cauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) where
  toFun t := ⟨fun z : ℂ ↦ t.val z,
    comp_quotientMk_mem_signTwisted_zero _, comp_quotientMk_mem_cauchyRiemannKernel_iff.2
      ⟨fun x ↦ ((Trivial.contMDiff_mk_iff.1 t.val.contMDiff).2 x).mdifferentiableAt one_ne_zero,
        (IsRealCauchyRiemannOperator.ofContMDiffSection_mem_ker_sobolevL_iff A _ _ hp _).1
          t.property⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- *The kernel of the realization on the plane.* Every element of the kernel of the realization,
$`p > 1`, is the Sobolev section of a smooth function $`\sigma` on $`\mathbb{C} / \Lambda`
({name}`TauCeti.IsRealCauchyRiemannOperator.exists_contMDiff_of_sobolevL_eq_zero`); this linear map
sends it to the lift $`\sigma \circ (\uparrow)`, a {lean}`Λ`-periodic solution of
$`\bar\partial v + \nu v + \mu \operatorname{conj}(v) = 0` on $`\mathbb{C}`. -/
def kerTorusCauchyRiemannSobolevLLift (hp : 1 < p) :
    (torusCauchyRiemannSobolevL A hν hμ p).ker →ₗ[ℝ]
      ↥(signTwisted ℝ Λ.subtype 0 ⊓
        cauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) :=
  (liftKer A hν hμ hp).comp
    (IsRealCauchyRiemannOperator.kerSobolevLEquivComap A _ _ hp).symm.toLinearMap

/-- The lift of the Sobolev section of a $`C^1` function {lean}`σ` in the kernel is
$`\sigma \circ (\uparrow)`. -/
@[simp]
theorem coe_kerTorusCauchyRiemannSobolevLLift_ofContMDiffSection (hp : 1 < p)
    {σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯}
    (hσ : SobolevSection.ofContMDiffSection A volume p 1 σ ∈
      (torusCauchyRiemannSobolevL A hν hμ p).ker) :
    (kerTorusCauchyRiemannSobolevLLift A hν hμ hp ⟨_, hσ⟩ : ℂ → ℂ) = fun z : ℂ ↦ σ z := by
  -- Unfold the composite `kerTorusCauchyRiemannSobolevLLift = liftKer ∘ kerSobolevLEquivComap.symm`
  -- (its `simp` unfolding times out on the kernel types).
  change (liftKer A hν hμ hp ((IsRealCauchyRiemannOperator.kerSobolevLEquivComap A _ _ hp).symm
    ⟨_, hσ⟩) : ℂ → ℂ) = _
  exact congrArg (fun t ↦ (liftKer A hν hμ hp t : ℂ → ℂ))
    (IsRealCauchyRiemannOperator.kerSobolevLEquivComap_symm_ofContMDiffSection A _ _ hp hσ)

private theorem liftKer_injective (hp : 1 < p) : Function.Injective (liftKer A hν hμ hp) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht ↦ Subtype.ext (ContMDiffSection.ext fun x ↦ ?_)
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact congrFun (congrArg Subtype.val ht) z

/-- Distinct elements of the kernel of the realization have distinct lifts. -/
theorem kerTorusCauchyRiemannSobolevLLift_injective (hp : 1 < p) :
    Function.Injective (kerTorusCauchyRiemannSobolevLLift A hν hμ hp) :=
  (liftKer_injective A hν hμ hp).comp
    (IsRealCauchyRiemannOperator.kerSobolevLEquivComap A _ _ hp).symm.injective

/-- *The kernel of the realization is the space of $`C^1` periodic solutions.* A {lean}`Λ`-periodic
solution {lean}`v` of $`\bar\partial v + \nu v + \mu \operatorname{conj}(v) = 0` on $`\mathbb{C}` is
the lift of an element of the kernel of the realization exactly when it is $`C^1`: it then descends
to a $`C^1` function on $`\mathbb{C} / \Lambda`. -/
theorem mem_range_kerTorusCauchyRiemannSobolevLLift_iff (hp : 1 < p)
    {v : ↥(signTwisted ℝ Λ.subtype 0 ⊓
      cauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z))} :
    v ∈ LinearMap.range (kerTorusCauchyRiemannSobolevLLift A hν hμ hp) ↔
      ContDiff ℝ 1 (v : ℂ → ℂ) := by
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    set t := (IsRealCauchyRiemannOperator.kerSobolevLEquivComap A _ _ hp).symm w
    have ht := (Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ∞) (by simp) _).1
      (Trivial.contMDiff_mk_iff.1 t.val.contMDiff).2
    exact contMDiff_iff_contDiff.1 ht
  -- Descend the periodic map `v` to `ℂ ⧸ Λ`.
  set σ : ℂ ⧸ Λ → ℂ :=
    signTwistedZeroEquivQuotientFun ℝ Λ ⟨(v : ℂ → ℂ), (Submodule.mem_inf.1 v.property).1⟩
  have hσv : (fun z : ℂ ↦ σ z) = (v : ℂ → ℂ) :=
    funext fun z ↦ signTwistedZeroEquivQuotientFun_apply_mk _ z
  have hσs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((1 : ℕ) : WithTop ℕ∞) σ := by
    refine (Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ∞) (by simp) σ).2 ?_
    rw [Function.comp_def, hσv]
    exact contMDiff_iff_contDiff.2 (by simpa using hv)
  let s : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯ :=
    ⟨σ, Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, hσs⟩⟩
  have hsσ : (s : ℂ ⧸ Λ → ℂ) = σ := ContMDiffSection.coeFn_mk _ _
  have hker : (fun z : ℂ ↦ s z) ∈ cauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) := by
    rw [hsσ, hσv]
    exact (Submodule.mem_inf.1 v.property).2
  have hs : SobolevSection.ofContMDiffSection A volume p 1 s ∈
      (torusCauchyRiemannSobolevL A hν hμ p).ker :=
    (IsRealCauchyRiemannOperator.ofContMDiffSection_mem_ker_sobolevL_iff A _ _ hp s).2
      (comp_quotientMk_mem_cauchyRiemannKernel_iff.1 hker).2
  exact ⟨⟨_, hs⟩, Subtype.ext ((coe_kerTorusCauchyRiemannSobolevLLift_ofContMDiffSection
    A hν hμ hp hs).trans hσv)⟩

/-- The lifts of the kernel of the realization, as maps on the plane, are the $`C^1` periodic
solutions ({name}`TauCeti.mem_range_kerTorusCauchyRiemannSobolevLLift_iff`). -/
theorem range_subtype_comp_kerTorusCauchyRiemannSobolevLLift (hp : 1 < p) :
    LinearMap.range ((Submodule.subtype _).comp (kerTorusCauchyRiemannSobolevLLift A hν hμ hp)) =
      signTwisted ℝ Λ.subtype 0 ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) := by
  ext v
  rw [Submodule.mem_inf, mem_contDiffCauchyRiemannKernel]
  refine ⟨?_, fun ⟨h₀, hk, hv⟩ ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    have hw := (mem_range_kerTorusCauchyRiemannSobolevLLift_iff A hν hμ hp).1 ⟨w, rfl⟩
    exact ⟨(kerTorusCauchyRiemannSobolevLLift A hν hμ hp w).property.1,
      (kerTorusCauchyRiemannSobolevLLift A hν hμ hp w).property.2, hw⟩
  · obtain ⟨w, hw⟩ := (mem_range_kerTorusCauchyRiemannSobolevLLift_iff A hν hμ hp
      (v := ⟨v, h₀, hk⟩)).2 hv
    exact ⟨w, congrArg Subtype.val hw⟩

/-- *The kernel of the realization as $`C^1` periodic solutions.* For $`p > 1`, lifting to the plane
is a linear equivalence from the kernel of the realization $`W^{1,p} \to L^p` of
$`\bar\partial + \nu + \mu \operatorname{conj}` on $`\mathbb{C} / \Lambda` onto the $`C^1`
{lean}`Λ`-periodic solutions on $`\mathbb{C}` of the operator with the lifted coefficients. -/
def kerTorusCauchyRiemannSobolevLEquiv (hp : 1 < p) :
    (torusCauchyRiemannSobolevL A hν hμ p).ker ≃ₗ[ℝ]
      ↥(signTwisted ℝ Λ.subtype 0 ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) :=
  (LinearEquiv.ofInjective ((Submodule.subtype _).comp
    (kerTorusCauchyRiemannSobolevLLift A hν hμ hp)) ((Submodule.injective_subtype _).comp
      (kerTorusCauchyRiemannSobolevLLift_injective A hν hμ hp))).trans
    (LinearEquiv.ofEq _ _ (range_subtype_comp_kerTorusCauchyRiemannSobolevLLift A hν hμ hp))

@[simp]
theorem coe_kerTorusCauchyRiemannSobolevLEquiv_apply (hp : 1 < p)
    (w : (torusCauchyRiemannSobolevL A hν hμ p).ker) :
    (kerTorusCauchyRiemannSobolevLEquiv A hν hμ hp w : ℂ → ℂ) =
      kerTorusCauchyRiemannSobolevLLift A hν hμ hp w := by
  -- Unfold with `delta`: generating the equation lemma of the definition times out.
  delta kerTorusCauchyRiemannSobolevLEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply,
    LinearMap.comp_apply, Submodule.coe_subtype]

/-- *The kernel of the realization is finite-dimensional* for every $`p > 1`, including
$`p = \infty`: it is the space of $`C^1` periodic solutions
({name}`TauCeti.kerTorusCauchyRiemannSobolevLEquiv`), which is also the kernel of the Fredholm
realization at $`p = 2`. -/
theorem finiteDimensional_ker_torusCauchyRiemannSobolevL (hp : 1 < p) :
    FiniteDimensional ℝ (torusCauchyRiemannSobolevL A hν hμ p).ker := by
  have := (isFredholm_torusCauchyRiemannSobolevL A hν hμ 2 ENNReal.one_lt_two
    ENNReal.ofNat_ne_top).finite_ker
  exact Module.Finite.equiv ((kerTorusCauchyRiemannSobolevLEquiv A hν hμ ENNReal.one_lt_two).trans
    (kerTorusCauchyRiemannSobolevLEquiv A hν hμ hp).symm)

open Complex in
open scoped Real in
/-- *The kernel of the realization of a twisted operator in its phase frame.* Let {lean}`c` be a
real linear form lifting the sign character {lean}`χ`,
$`\exp (2\pi i c \omega) = (-1)^{\chi} \omega` on {lean}`Λ`, and let the coefficients on
$`\mathbb{C} / \Lambda` be those of $`\bar\partial + \nu_0 + \mu_0 \operatorname{conj}` in the phase
frame $`e_c`: $`\nu = \nu_0 + \pi i (c(1) + i c(i))` and $`\mu = \mu_0 e_{-2c}` on $`\mathbb{C}`.
For $`p > 1`, the kernel of the realization on $`\mathbb{C} / \Lambda` is linearly equivalent, by
lifting and multiplying by $`e_c`, to the $`C^1` solutions of
$`\bar\partial v + \nu_0 v + \mu_0 \operatorname{conj}(v) = 0` twisted by {lean}`χ`. -/
def kerTorusCauchyRiemannSobolevLEquivSignTwisted (c : ℂ →L[ℝ] ℝ) {χ : Λ →+ ZMod 2}
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    {ν₀ μ₀ : ℂ → ℂ} (hν₀ : ∀ z : ℂ, ν z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ z = μ₀ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    (torusCauchyRiemannSobolevL A hν hμ p).ker ≃ₗ[ℝ]
      ↥(signTwisted ℝ Λ.subtype χ ⊓ contDiffCauchyRiemannKernel ν₀ μ₀) :=
  (kerTorusCauchyRiemannSobolevLEquiv A hν hμ hp).trans
    ((LinearEquiv.ofEq _ _ (by rw [funext hν₀, funext hμ₀])).trans
      (phaseContDiffKernelEquiv c hc ν₀ μ₀))

open Complex in
open scoped Real in
@[simp]
theorem coe_kerTorusCauchyRiemannSobolevLEquivSignTwisted_apply (c : ℂ →L[ℝ] ℝ)
    {χ : Λ →+ ZMod 2}
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    {ν₀ μ₀ : ℂ → ℂ} (hν₀ : ∀ z : ℂ, ν z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ z = μ₀ z * linearPhase (-2 • c) z) (hp : 1 < p)
    (w : (torusCauchyRiemannSobolevL A hν hμ p).ker) :
    (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hν hμ c hc hν₀ hμ₀ hp w : ℂ → ℂ) =
      linearPhase c * kerTorusCauchyRiemannSobolevLLift A hν hμ hp w := by
  simp [kerTorusCauchyRiemannSobolevLEquivSignTwisted]

/-- *Nondegeneracy from the periodic kernel.* If
$`\bar\partial v + \nu v + \mu \operatorname{conj}(v) = 0` has no nonzero {lean}`Λ`-periodic
solution on $`\mathbb{C}`, then the realization of the normal operator on $`\mathbb{C} / \Lambda` is
injective. -/
theorem ker_torusCauchyRiemannSobolevL_eq_bot (hp : 1 < p)
    (h : signTwisted ℝ Λ.subtype 0 ⊓
      cauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) = ⊥) :
    (torusCauchyRiemannSobolevL A hν hμ p).ker = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun w hw ↦ ?_
  have h0 : kerTorusCauchyRiemannSobolevLLift A hν hμ hp ⟨w, hw⟩ = 0 :=
    Subtype.ext ((Submodule.eq_bot_iff _).1 h _ (kerTorusCauchyRiemannSobolevLLift A hν hμ hp
      ⟨w, hw⟩).property)
  exact congrArg Subtype.val
    ((injective_iff_map_eq_zero _).1 (kerTorusCauchyRiemannSobolevLLift_injective A hν hμ hp) _ h0)

open Complex in
open scoped Real in
/-- *Nondegeneracy from a twisted kernel.* Let {lean}`c` be a real linear form lifting the sign
character {lean}`χ`, $`\exp (2\pi i c \omega) = (-1)^{\chi} \omega` on {lean}`Λ`, and let the
coefficients on $`\mathbb{C} / \Lambda` be those of
$`\bar\partial + \nu_0 + \mu_0 \operatorname{conj}` in the phase frame $`e_c`
({name}`TauCeti.phaseKernelEquiv`): $`\nu = \nu_0 + \pi i (c(1) + i c(i))` and
$`\mu = \mu_0 e_{-2c}` on $`\mathbb{C}`. If
$`\bar\partial v + \nu_0 v + \mu_0 \operatorname{conj}(v) = 0` has no nonzero solution twisted by
{lean}`χ`, then the realization on $`\mathbb{C} / \Lambda` of the periodic operator with
coefficients {lean}`ν` and {lean}`μ` is injective. -/
theorem ker_torusCauchyRiemannSobolevL_eq_bot_of_signTwisted (c : ℂ →L[ℝ] ℝ)
    {χ : Λ →+ ZMod 2}
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    {ν₀ μ₀ : ℂ → ℂ} (hν₀ : ∀ z : ℂ, ν z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ z = μ₀ z * linearPhase (-2 • c) z) (hp : 1 < p)
    (h : signTwisted ℝ Λ.subtype χ ⊓ cauchyRiemannKernel ν₀ μ₀ = ⊥) :
    (torusCauchyRiemannSobolevL A hν hμ p).ker = ⊥ := by
  refine ker_torusCauchyRiemannSobolevL_eq_bot A hν hμ hp ?_
  rw [funext hν₀, funext hμ₀]
  exact (signTwisted_inf_cauchyRiemannKernel_eq_bot_iff c hc ν₀ μ₀).1 h

end Sobolev

/-! ### Twisted operators on covers -/

section Cover

open Complex
open scoped Real

variable {Λ' : AddSubgroup ℂ} [DiscreteTopology Λ'] {ν'' μ'' : ℂ ⧸ Λ' → ℂ}
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  (hν'' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν'') (hμ'' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ'')
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {H : AddSubgroup Λ} {φ : H →+ ZMod 2}

omit [DiscreteTopology Λ] in
/-- *The kernel of a twisted operator on a cover, in its phase frame.* Let {lean}`H` be a subgroup
of {lean}`Λ` with image {lean}`Λ'`, so that $`\mathbb{C} / \Lambda'` covers the torus
$`\mathbb{C} / \Lambda`, and let {lean}`c` be a real linear form lifting a sign character {lean}`φ`
of {lean}`H`, $`\exp (2\pi i c \omega) = (-1)^{\varphi} \omega` on {lean}`H`. Let the coefficients
on $`\mathbb{C} / \Lambda'` be those of $`\bar\partial + \nu_0 + \mu_0 \operatorname{conj}` in the
phase frame $`e_c`: $`\nu'' = \nu_0 + \pi i (c(1) + i c(i))` and $`\mu'' = \mu_0 e_{-2c}` on
$`\mathbb{C}`. For $`p > 1`, the kernel of the realization on $`\mathbb{C} / \Lambda'` is linearly
equivalent, by lifting and multiplying by $`e_c`, to the $`C^1` solutions of
$`\bar\partial v + \nu_0 v + \mu_0 \operatorname{conj}(v) = 0` twisted along {lean}`H` by {lean}`φ`.
For $`H = \Lambda` this is {name}`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwisted`. -/
def kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict (hΛ' : Λ' = H.map Λ.subtype)
    (c : ℂ →L[ℝ] ℝ)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype.domRestrict H g)) = (((-1 : ℤˣ) ^ φ g : ℤˣ) : ℂ))
    {ν₀ μ₀ : ℂ → ℂ} (hν₀ : ∀ z : ℂ, ν'' z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ'' z = μ₀ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker ≃ₗ[ℝ]
      ↥(signTwisted ℝ (Λ.subtype.domRestrict H) φ ⊓ contDiffCauchyRiemannKernel ν₀ μ₀) :=
  (kerTorusCauchyRiemannSobolevLEquiv A' hν'' hμ'' hp).trans
    ((LinearEquiv.ofEq _ _ (by subst hΛ'; rw [signTwisted_subtype_map_zero, funext hν₀,
      funext hμ₀])).trans (phaseContDiffKernelEquiv c hc ν₀ μ₀))

omit [DiscreteTopology Λ] in
@[simp]
theorem coe_kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict_apply
    (hΛ' : Λ' = H.map Λ.subtype) (c : ℂ →L[ℝ] ℝ)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype.domRestrict H g)) = (((-1 : ℤˣ) ^ φ g : ℤˣ) : ℂ))
    {ν₀ μ₀ : ℂ → ℂ} (hν₀ : ∀ z : ℂ, ν'' z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ'' z = μ₀ z * linearPhase (-2 • c) z) (hp : 1 < p)
    (w : (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker) :
    (kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict A' hν'' hμ'' hΛ' c hc hν₀ hμ₀ hp w :
      ℂ → ℂ) = linearPhase c * kerTorusCauchyRiemannSobolevLLift A' hν'' hμ'' hp w := by
  simp [kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict]

end Cover

end TauCeti
