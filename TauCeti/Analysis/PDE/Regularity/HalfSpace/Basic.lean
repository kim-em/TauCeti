/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Basic
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.Analysis.Sobolev.W1p.TangentialDerivative
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# $`H^2` regularity and the global $`H^2` estimate up to the boundary of a half-space

Let $`\Omega = \{x \mid c < \langle x, \nu \rangle\}` be an open half-space in $`\mathbb{R}^n`, let
$`a` be a coefficient field that is uniformly elliptic and bounded on $`\Omega` and Lipschitz there,
and let $`u \in H^1_0(\Omega)` be the weak solution of the Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u) = f` in $`\Omega`, $`u = 0` on $`\partial\Omega`, with
$`f \in L^2(\Omega)`.

This file proves that $`u \in H^2(\Omega)`: every second weak derivative of $`u` exists and lies in
$`L^2(\Omega)`, globally on $`\Omega` and not only on compactly contained subsets, with the global
estimate

$`\|\partial_w \partial_y u\|_{L^2(\Omega)} \le C \|y\| \|w\| (\|f\|_{L^2(\Omega)} + K \|\nabla u\|_{L^2(\Omega)}) / \lambda`,
$`C = (n + 2)^2 (1 + \Lambda / \lambda)`,

where $`\lambda \le \Lambda` are the ellipticity constants, $`K` is the Lipschitz constant of $`a`
and $`n` is the dimension. The proof uses only that every translation parallel to the hyperplane
$`\langle x, \nu \rangle = 0` maps $`\Omega` into itself, so it also covers slabs and the whole
space.

This is the model of global $`H^2` regularity: flattening the boundary of a $`C^2` domain turns the
equation in each chart into one on a half-space with Lipschitz coefficients.

The file also takes the first step of higher regularity up to the boundary. When the coefficients
are smooth on a convex such domain, with Lipschitz first derivatives, and $`f` has a weak derivative
in $`L^2(\Omega)` along a direction $`\tau` parallel to the hyperplane, the derivative
$`\partial_\tau u` again has zero boundary values and solves a Dirichlet problem with forcing in
$`L^2(\Omega)`, so the $`H^2` result applies to it: the third derivatives of $`u` with at least one
tangential direction lie in $`L^2(\Omega)`. The induction on the order, $`H^{m+2}` regularity for
data in $`H^m(\Omega)` and coefficients of class $`C^{m+1}` with bounded derivatives, including
$`u \in H^3(\Omega)` for $`f \in H^1(\Omega)`, is in
{module -checked}`TauCeti.Analysis.PDE.Regularity.HalfSpace.HigherOrder.Basic`.

## The argument

The proof is the classical one (Evans, §6.3.2, Theorems 4 and 5).

* *Tangential directions.* Translations parallel to $`\partial\Omega` map $`\Omega` onto itself, so
  the difference quotients of $`u` in such a direction stay in $`H^1_0(\Omega)` and are admissible
  test functions. The difference-quotient argument then bounds $`\partial_\tau \nabla u` in
  $`L^2(\Omega)` for every tangential $`\tau`
  ({name (full := TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzOnWith_of_mapsTo)}`UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzOnWith_of_mapsTo`).
  Since weak derivatives commute, this gives every second derivative except
  $`\partial_\nu \partial_\nu u`.
* *The normal direction.* Write $`Pz = z - (\langle z, \nu \rangle / \|\nu\|^2) \nu` for the
  projection onto the hyperplane and $`\nu' = \nu / \|\nu\|^2`. Against a test function $`\varphi`,
  splitting
  $`\nabla\varphi = \langle \nabla\varphi, \nu \rangle \nu' + \sum_i \langle \nabla\varphi, P e_i \rangle e_i`
  turns the equation into
  $`\int (\partial_\nu \varphi) W + \sum_{ij} \int (\partial_{P e_i} \varphi) a^{ij} \partial_j u = \int f \varphi`,
  where $`W = \sum_j \langle \nu', a e_j \rangle \partial_j u`. By the Leibniz rule for Lipschitz
  factors ({name}`TauCeti.HasWeakLineDerivOn.lipschitzOnWith_smul`) each $`a^{ij} \partial_j u` has
  an $`L^2` weak derivative in the tangential direction $`P e_i`, so $`W` has an $`L^2` weak
  derivative in the direction $`\nu`. Now
  $`W - \sum_j \langle \nu', a e_j \rangle \partial_{P e_j} u = \langle \nu', a \nu' \rangle \partial_\nu u`,
  and ellipticity gives $`\langle \nu', a \nu' \rangle \ge \lambda \|\nu'\|^2 > 0`. Multiplying by
  the Lipschitz function $`\langle \nu', a \nu' \rangle^{-1}` shows that
  $`\partial_\nu \partial_\nu u` exists in $`L^2(\Omega)`.
* *Tangential derivatives.* Since $`u \in H^2(\Omega)`, the difference quotients of $`u` along a
  tangential $`\tau` converge to $`\partial_\tau u` in $`H^1(\Omega)`, so
  $`\partial_\tau u \in H^1_0(\Omega)`
  ({name}`TauCeti.W1p.mem_w1p0Submodule_of_hasWeakLineDerivOn`). Differentiating the equation
  ({name}`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn`) shows that
  it solves
  $`-\partial_i(a^{ij} \partial_j(\partial_\tau u)) = \partial_\tau f + \sum_{ij} (\partial_i \partial_\tau a^{ij} \partial_j u + \partial_\tau a^{ij} \partial_i \partial_j u)`,
  whose right side lies in $`L^2(\Omega)` because the first two derivatives of the coefficients are
  bounded on $`\Omega`.

Every step comes with a bound. The Leibniz rule for a bounded Lipschitz factor bounds the derivative
of a product ({name}`TauCeti.HasWeakLineDerivOn.exists_norm_le_lipschitzOnWith_smul`), and for a
unit normal the reciprocal $`\langle \nu, a \nu \rangle^{-1}` is bounded by $`\lambda^{-1}` and
$`K / \lambda^2`-Lipschitz. The tangential bounds then control $`\partial_\nu \partial_\nu u`, and a
general pair of directions splits into normal and tangential parts.

## Main declarations

* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_mapsTo`:
  on a domain mapped into itself by the translations parallel to a hyperplane, every first
  derivative of the solution has an $`L^2(\Omega)` weak derivative in every direction, with the
  global estimate.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_mapsTo`: on such a domain the
  solution lies in $`W^{2,2}(\Omega)`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_halfSpace`
  and {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_halfSpace`: the half-space
  case.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_of_mapsTo` and
  {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_of_halfSpace`: the
  corresponding second-order graph norm bounds.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_w1p_of_mapsTo` and its
  half-space case
  {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_w1p_of_halfSpace`: every first
  derivative of the solution lies in $`H^1(\Omega)`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_of_mapsTo` and its half-space
  case {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_of_halfSpace`: for
  Lipschitz coefficients, a tangential derivative of the solution lies in $`H^1_0(\Omega)`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_isWeakSolutionDirichlet_of_mapsTo`
  and its half-space case
  {forward (full := TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_isWeakSolutionDirichlet_of_halfSpace)}`UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_isWeakSolutionDirichlet_of_halfSpace`:
  a tangential derivative of the solution lies in $`H^1_0(\Omega)` and solves a Dirichlet problem
  with $`L^2` forcing.
* {forward (full := TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_hasWeakLineDerivOn_gradient_of_mapsTo)}`UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_hasWeakLineDerivOn_gradient_of_mapsTo`
  and its half-space case
  {forward (full := TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_hasWeakLineDerivOn_gradient_of_halfSpace)}`UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_hasWeakLineDerivOn_gradient_of_halfSpace`:
  the third derivatives of the solution with a tangential direction lie in
  $`L^2(\Omega)`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §6.3.2, Theorems 4 and 5.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 8.12.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace Matrix NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam c : ℝ} {K : ℝ≥0} {ν : EuclideanSpace ℝ ι}

omit [DecidableEq ι] in
/-- Splitting the gradient of a test function {lean}`φ` along {lean}`ν` and the subspace orthogonal
to {lean}`ν` (with $`P` the orthogonal projection onto {lean}`(ℝ ∙ ν)ᗮ`) turns the energy form
$`a(u, \varphi)` into the sum of the normal term
$`\int (\partial_\nu \varphi) \sum_j \langle \nu', a e_j \rangle \partial_j u` and the tangential
terms $`\sum_{ij} \int (\partial_{P e_i} \varphi) a^{ij} \partial_j u`. -/
private theorem setIntegral_energyFormH1_split
    {U : W1p mu Omega 2} {f : Lp ℝ 2 (mu.restrict Omega)}
    (hloc : ∀ p j, LocallyIntegrableOn (fun x => matrixBilinearForm (a x) p
      (EuclideanSpace.basisFun ι ℝ j) •
        ⟪W1p.gradient U x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ) Omega mu)
    (hU : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu)
    (φ : 𝓓(Omega, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x ν •
      ∑ j, matrixBilinearForm (a x) ((‖ν‖ ^ 2)⁻¹ • ν) (EuclideanSpace.basisFun ι ℝ j) •
        ⟪W1p.gradient U x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ ∂mu +
      ∑ i, ∑ j, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x
        ((ℝ ∙ ν)ᗮ.starProjection (EuclideanSpace.basisFun ι ℝ i)) •
        (matrixBilinearForm (a x) (EuclideanSpace.basisFun ι ℝ i)
          (EuclideanSpace.basisFun ι ℝ j) •
          ⟪W1p.gradient U x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ) ∂mu =
      ∫ x in Omega, f x * φ x ∂mu := by
  set b := EuclideanSpace.basisFun ι ℝ
  set ν' : EuclideanSpace ℝ ι := (‖ν‖ ^ 2)⁻¹ • ν
  set P := (ℝ ∙ ν)ᗮ.starProjection
  have hφ : Differentiable ℝ (φ : EuclideanSpace ℝ ι → ℝ) := φ.contDiff.differentiable (by simp)
  have hW := locallyIntegrableOn_finsetSum Finset.univ fun j _ => hloc ν' j
  have hI : ∀ (v p : EuclideanSpace ℝ ι) j, Integrable (fun x =>
      lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x v •
        (matrixBilinearForm (a x) p (b j) • ⟪W1p.gradient U x, b j⟫_ℝ)) mu :=
    fun v p j => integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc p j) φ v
  have hIW : Integrable (fun x => lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x ν •
      ∑ j, matrixBilinearForm (a x) ν' (b j) • ⟪W1p.gradient U x, b j⟫_ℝ) mu :=
    integrable_lineDeriv_smul_of_locallyIntegrableOn hW φ ν
  have hpt : ∫ x in Omega, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x) (W1p.gradient U x) ∂mu =
      ∫ x in Omega, (lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x ν •
        ∑ j, matrixBilinearForm (a x) ν' (b j) • ⟪W1p.gradient U x, b j⟫_ℝ +
        ∑ i, ∑ j, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (P (b i)) •
          (matrixBilinearForm (a x) (b i) (b j) • ⟪W1p.gradient U x, b j⟫_ℝ)) ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx, ← ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      b.bilin_eq_inner_mul_sum_add_sum_sum_inner_starProjection b _ ν]
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, RCLike.ofReal_real_eq_id, id_eq,
      real_inner_comm (gradient (φ : EuclideanSpace ℝ ι → ℝ) x), real_inner_comm (W1p.gradient U x),
      inner_gradient_left, (hφ x).lineDeriv_eq_fderiv, smul_eq_mul, Finset.mul_sum, ν', P]
  rw [← hU φ, energyFormH1_zero_zero_eq_setIntegral, hpt,
    integral_add hIW.integrableOn (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hI (P (b i)) (b i) j).integrableOn),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hI (P (b i)) (b i) j).integrableOn,
    setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ ν]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hI (P (b i)) (b i) j).integrableOn]
  exact Finset.sum_congr rfl fun j _ =>
    (setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (P (b i))).symm

omit [DecidableEq ι] in
/-- *The equation gives a normal derivative.* Let $`u \in H^1(\Omega)` satisfy
$`a(u, \varphi) = \int_{\Omega} f \varphi` for every test function $`\varphi`, where {lean}`a` is
the energy form of the coefficient field. Let $`\nu' = \nu / \|\nu\|^2` and let $`P` be the
orthogonal projection onto the subspace {lean}`(ℝ ∙ ν)ᗮ` orthogonal to {lean}`ν`. If each product
$`a^{ij} \partial_j u` has a weak derivative $`G_{ij}` in the tangential direction $`P e_i`, then
$`\sum_j \langle \nu', a e_j \rangle \partial_j u` has the weak derivative
$`-(f + \sum_{ij} G_{ij})` in the direction {lean}`ν`. -/
private theorem hasWeakLineDerivOn_sum_smul_inner_gradient
    {f : Lp ℝ 2 (mu.restrict Omega)} {U : W1p mu Omega 2}
    (hU : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu)
    {G : ι → ι → EuclideanSpace ℝ ι → ℝ}
    (hG : ∀ i j, HasWeakLineDerivOn mu Omega
      (fun x => matrixBilinearForm (a x) (EuclideanSpace.basisFun ι ℝ i)
          (EuclideanSpace.basisFun ι ℝ j) • ⟪W1p.gradient U x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ)
      (G i j) ((ℝ ∙ ν)ᗮ.starProjection (EuclideanSpace.basisFun ι ℝ i))) :
    HasWeakLineDerivOn mu Omega (fun x => ∑ j, matrixBilinearForm (a x) ((‖ν‖ ^ 2)⁻¹ • ν)
        (EuclideanSpace.basisFun ι ℝ j) • ⟪W1p.gradient U x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ)
      (fun x => -(f x + ∑ i, ∑ j, G i j x)) ν := by
  set b := EuclideanSpace.basisFun ι ℝ
  set ν' : EuclideanSpace ℝ ι := (‖ν‖ ^ 2)⁻¹ • ν
  set P := (ℝ ∙ ν)ᗮ.starProjection
  -- The weak derivatives already give local integrability in each basis direction.
  have hloc : ∀ p j, LocallyIntegrableOn (fun x => matrixBilinearForm (a x) p (b j) •
      ⟪W1p.gradient U x, b j⟫_ℝ) Omega mu := fun p j => by
    simp_rw [← sum_inner_mul_matrixBilinearForm p (b j), Finset.sum_smul, mul_smul]
    exact locallyIntegrableOn_finsetSum Finset.univ fun i _ =>
      (hG i j).locallyIntegrableOn.smul ⟪p, b i⟫_ℝ
  have hW := locallyIntegrableOn_finsetSum Finset.univ fun j _ => hloc ν' j
  have hGloc : LocallyIntegrableOn (fun x => ∑ i, ∑ j, G i j x) Omega mu :=
    locallyIntegrableOn_finsetSum Finset.univ fun i _ =>
      locallyIntegrableOn_finsetSum Finset.univ fun j _ => (hG i j).locallyIntegrableOn_deriv
  have hfloc : LocallyIntegrableOn (f : EuclideanSpace ℝ ι → ℝ) Omega mu :=
    Lp.locallyIntegrableOn f (by norm_num)
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hW, (hfloc.add hGloc).neg,
    fun φ => ?_⟩
  -- The weak equation, with the gradient of `φ` split along `ν` and `(ℝ ∙ ν)ᗮ`.
  have heq := setIntegral_energyFormH1_split (ν := ν) hloc hU φ
  -- Each tangential term moves its derivative onto the coefficient product.
  have htan : ∀ i j, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (P (b i)) •
      (matrixBilinearForm (a x) (b i) (b j) • ⟪W1p.gradient U x, b j⟫_ℝ) ∂mu =
        -∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • G i j x ∂mu := fun i j =>
    (hG i j).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hIG : ∀ i j, Integrable (fun x => (φ : EuclideanSpace ℝ ι → ℝ) x • G i j x) mu :=
    fun i j => φ.integrable_smul (hG i j).locallyIntegrableOn_deriv
  have hR : -∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • -(f x + ∑ i, ∑ j, G i j x) ∂mu =
      (∫ x in Omega, f x * φ x ∂mu) +
        ∑ i, ∑ j, ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • G i j x ∂mu := by
    simp only [smul_neg, integral_neg, neg_neg, smul_add]
    rw [integral_add (φ.integrable_smul hfloc) (φ.integrable_smul hGloc),
      ← setIntegral_smul_eq_integral_smul φ]
    refine congrArg₂ (· + ·) (by simp only [smul_eq_mul, mul_comm]) ?_
    simp only [Finset.smul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hIG i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hIG i j
  rw [hR, ← heq]
  simp only [b, P] at htan ⊢
  simp only [htan, Finset.sum_neg_distrib]
  ring

/-- *A coefficient times a first derivative, with a bound.* Let {lean}`a` be uniformly elliptic and
bounded on $`\Omega` with upper constant $`\Lambda`, with $`x \mapsto a(x)` {lean}`K`-Lipschitz on
$`\Omega` as a bilinear form. If $`\partial_z u` has a weak derivative of $`L^2(\Omega)` norm at
most {lean}`C` in the direction {lean}`v`, then so does $`\langle p, a q \rangle \partial_z u`, with
norm at most $`\Lambda \|p\| \|q\| C + K \|p\| \|q\| \|v\| \|z\| \|\nabla u\|`. -/
private theorem exists_norm_le_hasWeakLineDerivOn_matrixBilinearForm_smul
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega) {U : W1p mu Omega 2}
    (p q : EuclideanSpace ℝ ι) {z v : EuclideanSpace ℝ ι} {C : ℝ}
    {G₀ : Lp ℝ 2 (mu.restrict Omega)} (hG₀n : ‖G₀‖ ≤ C)
    (hG₀ : HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient U x, z⟫_ℝ) G₀ v) :
    ∃ G : Lp ℝ 2 (mu.restrict Omega),
      ‖G‖ ≤ Lam * ‖p‖ * ‖q‖ * C + K * ‖p‖ * ‖q‖ * ‖v‖ * (‖z‖ * ‖W1p.gradient U‖) ∧
        HasWeakLineDerivOn mu Omega
          (fun x => matrixBilinearForm (a x) p q • ⟪W1p.gradient U x, z⟫_ℝ) G v := by
  obtain ⟨G, hGn, hG⟩ := hG₀.exists_norm_le_lipschitzOnWith_smul
    (lipschitzOnWith_matrixBilinearForm_apply_apply hK p q)
    (fun _ hx => ha.norm_point_matrixBilinearForm_le hx p q)
    ((Lp.memLp (W1p.gradient U)).inner_const z) (Lp.memLp G₀)
  refine ⟨G, hGn.trans ?_, hG⟩
  rw [← Lp.norm_def]
  push_cast
  have hc : 0 ≤ Lam * ‖p‖ * ‖q‖ :=
    mul_nonneg (mul_nonneg ha.upper_nonneg (norm_nonneg p)) (norm_nonneg q)
  have hK' : 0 ≤ (K : ℝ) * ‖p‖ * ‖q‖ * ‖v‖ := by positivity
  have hz : (eLpNorm (fun x => ⟪W1p.gradient U x, z⟫_ℝ) 2 (mu.restrict Omega)).toReal ≤
      ‖z‖ * ‖W1p.gradient U‖ := by
    simpa [Lp.norm_def] using ENNReal.toReal_mono (by finiteness)
      (eLpNorm_inner_const_le (𝕜 := ℝ) (μ := mu.restrict Omega) (W1p.gradient U) z 2)
  exact add_le_add (mul_le_mul_of_nonneg_left hG₀n hc) (mul_le_mul_of_nonneg_left hz hK')

/-- *Dividing by the normal coefficient.* Let $`\|e\| = 1` and let {lean}`a` be uniformly elliptic
and bounded on $`\Omega` with constants $`\lambda` and $`\Lambda`, with $`x \mapsto a(x)`
{lean}`K`-Lipschitz on $`\Omega` as a bilinear form. If $`\langle e, a e \rangle \partial_e u` has
the weak derivative $`R \in L^2(\Omega)` in the direction {lean}`e`, then $`\partial_e u` has a weak
derivative in the direction {lean}`e` of $`L^2(\Omega)` norm at most
$`\|R\| / \lambda + \Lambda K \|\nabla u\| / \lambda^2`. -/
private theorem exists_norm_le_hasWeakLineDerivOn_inner_gradient_of_matrixBilinearForm_mul
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega) {U : W1p mu Omega 2}
    {R : Lp ℝ 2 (mu.restrict Omega)}
    (hR : HasWeakLineDerivOn mu Omega
      (fun x => matrixBilinearForm (a x) e e * ⟪W1p.gradient U x, e⟫_ℝ) R e) :
    ∃ G : Lp ℝ 2 (mu.restrict Omega),
      ‖G‖ ≤ ‖R‖ / lam + Lam * (K * ‖W1p.gradient U‖) / lam ^ 2 ∧
        HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient U x, e⟫_ℝ) G e := by
  have hlam := ha.pos
  have hΩm : MeasurableSet (Omega : Set (EuclideanSpace ℝ ι)) := Omega.isOpen.measurableSet
  have hβL := lipschitzOnWith_matrixBilinearForm_apply_apply hK e e
  have hβb : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖matrixBilinearForm (a x) e e‖ ≤ Lam :=
    fun x hx => (ha.norm_point_matrixBilinearForm_le hx e e).trans_eq (by rw [he, mul_one, mul_one])
  have hQm : MemLp (fun x => matrixBilinearForm (a x) e e * ⟪W1p.gradient U x, e⟫_ℝ) 2
      (mu.restrict Omega) :=
    (memLp_top_of_bound (hβL.continuousOn.aestronglyMeasurable hΩm) Lam
      ((ae_restrict_mem hΩm).mono hβb)).mul ((Lp.memLp (W1p.gradient U)).inner_const e)
  have hQn : (eLpNorm (fun x => matrixBilinearForm (a x) e e * ⟪W1p.gradient U x, e⟫_ℝ) 2
      (mu.restrict Omega)).toReal ≤ Lam * ‖W1p.gradient U‖ := by
    rw [← Lp.norm_toLp _ hQm]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hQm.coeFn_toLp, ae_restrict_mem hΩm] with x hx hxΩ
    rw [hx, norm_mul]
    exact mul_le_mul (hβb x hxΩ) ((norm_inner_le_norm _ _).trans_eq (by rw [he, mul_one]))
      (norm_nonneg _) ha.upper_nonneg
  -- Ellipticity: the reciprocal of `⟪e, a e⟫` is bounded by `λ⁻¹` and `K / λ²`-Lipschitz on `Ω`.
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
  have hrb : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      ‖(matrixBilinearForm (a x) e e)⁻¹‖ ≤ lam⁻¹ := fun x hx =>
    (norm_inv_matrixBilinearForm_self_le ha hx e).trans_eq (by rw [he, one_pow, mul_one])
  -- Multiplying by `⟪e, a e⟫⁻¹` gives the normal second derivative.
  obtain ⟨G, hGn, hG⟩ := hR.exists_norm_le_lipschitzOnWith_smul
    (lipschitzOnWith_inv_matrixBilinearForm_self ha hK he0) hrb hQm (Lp.memLp R)
  refine ⟨G, hGn.trans ?_, hG.congr_ae ?_⟩
  · have hcoe : ((K * ‖e‖₊ * ‖e‖₊ / (lam * ‖e‖ ^ 2).toNNReal ^ 2 : ℝ≥0) : ℝ) =
        K / lam ^ 2 := by
      push_cast
      rw [Real.coe_toNNReal _ (by positivity), he, one_pow, mul_one, mul_one, mul_one]
    rw [← Lp.norm_def, hcoe, he, mul_one]
    calc lam⁻¹ * ‖R‖ + K / lam ^ 2 * (eLpNorm (fun x => matrixBilinearForm (a x) e e *
          ⟪W1p.gradient U x, e⟫_ℝ) 2 (mu.restrict Omega)).toReal
        ≤ lam⁻¹ * ‖R‖ + K / lam ^ 2 * (Lam * ‖W1p.gradient U‖) := by gcongr
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem hΩm] with x hx
    have hne : matrixBilinearForm (a x) e e ≠ 0 := (hlam.trans_le (by
      simpa only [matrixBilinearForm_self, he, one_pow, mul_one] using ha.lower_bound hx e)).ne'
    simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

omit [DecidableEq ι] [mu.IsAddHaarMeasure] in
/-- The combination $`-(f + \sum_i \sum_j G_{ij}) - \sum_j T_j` of elements of $`L^2(\Omega)` with
$`\|G_{ij}\| \le D` and $`\|T_j\| \le D` has norm at most $`\|f\| + n (n + 1) D`, and is represented
by the pointwise combination. -/
private theorem exists_norm_le_ae_eq_neg_add_sum_sub_sum (f : Lp ℝ 2 (mu.restrict Omega))
    (G : ι → ι → Lp ℝ 2 (mu.restrict Omega)) (T : ι → Lp ℝ 2 (mu.restrict Omega)) {D : ℝ}
    (hG : ∀ i j, ‖G i j‖ ≤ D) (hT : ∀ j, ‖T j‖ ≤ D) :
    ∃ R : Lp ℝ 2 (mu.restrict Omega),
      ‖R‖ ≤ ‖f‖ + Fintype.card ι * (Fintype.card ι + 1) * D ∧
        (R : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
          fun x => -(f x + ∑ i, ∑ j, G i j x) - ∑ j, T j x := by
  refine ⟨-(f + ∑ i, ∑ j, G i j) - ∑ j, T j, ?_, ?_⟩
  · have hs1 : ‖∑ i, ∑ j, G i j‖ ≤ Fintype.card ι * Fintype.card ι * D :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => hG i j)).trans_eq (by simp [mul_assoc])
    have hs2 : ‖∑ j, T j‖ ≤ Fintype.card ι * D :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ => hT j).trans_eq (by simp)
    calc ‖-(f + ∑ i, ∑ j, G i j) - ∑ j, T j‖ ≤ ‖f + ∑ i, ∑ j, G i j‖ + ‖∑ j, T j‖ := by
          rw [← norm_neg (f + _)]
          exact norm_sub_le _ _
      _ ≤ ‖f‖ + Fintype.card ι * Fintype.card ι * D + Fintype.card ι * D := by
          linarith [norm_add_le f (∑ i, ∑ j, G i j)]
      _ = _ := by ring
  · have hGs : ∀ i, (⇑(∑ j, G i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
        fun x => ∑ j, G i j x := fun i => Lp.coeFn_fun_finsetSum _ _
    filter_upwards [Lp.coeFn_sub (-(f + ∑ i, ∑ j, G i j)) (∑ j, T j),
      Lp.coeFn_neg (f + ∑ i, ∑ j, G i j), Lp.coeFn_add f (∑ i, ∑ j, G i j),
      Lp.coeFn_fun_finsetSum Finset.univ (fun i => ∑ j, G i j),
      Lp.coeFn_fun_finsetSum Finset.univ T, ae_all_iff.2 hGs] with x h1 h2 h3 h4 h5 h6
    simp only [h1, Pi.sub_apply, h2, Pi.neg_apply, h3, Pi.add_apply, h4, h5, h6]

/-- *The normal second derivative, with a bound.* Let $`\|e\| = 1`, let {lean}`a` be uniformly
elliptic and bounded on $`\Omega` with constants $`\lambda` and $`\Lambda`, with $`x \mapsto a(x)`
{lean}`K`-Lipschitz on $`\Omega` as a bilinear form, and let $`u \in H^1(\Omega)` satisfy
$`a(u, \varphi) = \int_{\Omega} f \varphi` for every test function $`\varphi`. Suppose that for all
$`y` and every $`\tau` orthogonal to {lean}`e`, the derivative $`\partial_y u` has a weak derivative
in the direction $`\tau` of $`L^2(\Omega)` norm at most $`\|y\| \|\tau\| M`. Then $`\partial_e u`
has a weak derivative in the direction {lean}`e` of $`L^2(\Omega)` norm at most

$`(\|f\| + n (n + 1) (\Lambda M + K \|\nabla u\|)) / \lambda + \Lambda K \|\nabla u\| / \lambda^2`,

where $`n` is the dimension. -/
private theorem exists_norm_le_hasWeakLineDerivOn_inner_gradient_normal
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {U : W1p mu Omega 2}
    (hU : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu)
    {M : ℝ} (hM : 0 ≤ M)
    (htan : ∀ y τ, ⟪τ, e⟫_ℝ = 0 → ∃ G : Lp ℝ 2 (mu.restrict Omega), ‖G‖ ≤ ‖y‖ * ‖τ‖ * M ∧
      HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient U x, y⟫_ℝ) G τ) :
    ∃ G : Lp ℝ 2 (mu.restrict Omega),
      ‖G‖ ≤ (‖f‖ + Fintype.card ι * (Fintype.card ι + 1) *
          (Lam * M + K * ‖W1p.gradient U‖)) / lam + Lam * (K * ‖W1p.gradient U‖) / lam ^ 2 ∧
        HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient U x, e⟫_ℝ) G e := by
  set b := EuclideanSpace.basisFun ι ℝ
  -- `P` is the orthogonal projection onto `(ℝ ∙ e)ᗮ`.
  set P := (ℝ ∙ e)ᗮ.starProjection
  set D : ℝ := Lam * M + K * ‖W1p.gradient U‖
  have hν' : (‖e‖ ^ 2)⁻¹ • e = e := by simp [he]
  have hb : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hP : ∀ z, ⟪P z, e⟫_ℝ = 0 := inner_starProjection_orthogonal_singleton_eq_zero ℝ e
  have hPb : ∀ i, ‖P (b i)‖ ≤ 1 := fun i =>
    (Submodule.norm_starProjection_apply_le _ (b i)).trans_eq (hb i)
  have hgK : 0 ≤ (K : ℝ) * ‖W1p.gradient U‖ := by positivity
  -- The tangential terms `Gᵢⱼ = ∂_{P eᵢ} (aⁱʲ ∂ⱼu)`, each of norm at most `D`.
  choose G hGn hG using fun i j =>
    have h := htan (b j) (P (b i)) (hP (b i))
    exists_norm_le_hasWeakLineDerivOn_matrixBilinearForm_smul ha hK (b i) (b j) (C := M)
      (h.choose_spec.1.trans (by rw [hb, one_mul]; exact mul_le_of_le_one_left hM (hPb i)))
      h.choose_spec.2
  have hGD : ∀ i j, ‖G i j‖ ≤ D := fun i j => (hGn i j).trans (by
    simp only [hb, mul_one, one_mul, D]
    linarith only [mul_le_mul_of_nonneg_left (hPb i) hgK])
  -- The terms `Tⱼ = ∂_e (⟪e, a eⱼ⟫ ∂_{P eⱼ}u)`, each of norm at most `D`, where weak derivatives
  -- commute: `∂_e ∂_{P eⱼ}u = ∂_{P eⱼ} ∂_e u`.
  choose T hTn hT using fun j =>
    have h := htan e (P (b j)) (hP (b j))
    exists_norm_le_hasWeakLineDerivOn_matrixBilinearForm_smul ha hK ((‖e‖ ^ 2)⁻¹ • e) (b j)
      (h.choose_spec.1.trans_eq (by rw [he, one_mul]))
      (W1p.hasWeakLineDerivOn_inner_gradient_comm h.choose_spec.2)
  have hTD : ∀ j, ‖T j‖ ≤ D := fun j => (hTn j).trans (by
    simp only [hν']
    simp only [he, hb, mul_one, D]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hM (hPb j)) ha.upper_nonneg
    linarith only [h1, mul_le_mul_of_nonneg_left (hPb j) hgK])
  -- The normal derivative of `W = ∑ⱼ ⟪e, a eⱼ⟫ ∂ⱼu`, from the equation.
  have hW := hasWeakLineDerivOn_sum_smul_inner_gradient hU (G := fun i j => G i j) hG
  -- Subtracting the tangential parts leaves `⟪e, a e⟫ ∂_e u`, whose derivative is `R`.
  have hnormal : ∀ x, ∑ j, matrixBilinearForm (a x) ((‖e‖ ^ 2)⁻¹ • e) (b j) •
        ⟪W1p.gradient U x, b j⟫_ℝ -
      ∑ j, matrixBilinearForm (a x) ((‖e‖ ^ 2)⁻¹ • e) (b j) • ⟪W1p.gradient U x, P (b j)⟫_ℝ =
      matrixBilinearForm (a x) ((‖e‖ ^ 2)⁻¹ • e) ((‖e‖ ^ 2)⁻¹ • e) * ⟪W1p.gradient U x, e⟫_ℝ :=
    fun x => by
      simpa only [RCLike.ofReal_real_eq_id, id_eq, real_inner_comm (W1p.gradient U x),
        smul_eq_mul, P] using b.sum_apply_mul_inner_sub_sum_apply_mul_inner_starProjection
          (matrixBilinearForm (a x) ((‖e‖ ^ 2)⁻¹ • e)) e (W1p.gradient U x)
  obtain ⟨R, hRn, hRae⟩ := exists_norm_le_ae_eq_neg_add_sum_sub_sum f G T hGD hTD
  have hR := ((hW.sub (HasWeakLineDerivOn.sum Finset.univ fun j _ => hT j)).congr_ae
    (Eventually.of_forall fun x => hnormal x)).congr_ae_deriv hRae.symm
  rw [hν'] at hR
  obtain ⟨G', hG'n, hG'⟩ :=
    exists_norm_le_hasWeakLineDerivOn_inner_gradient_of_matrixBilinearForm_mul he ha hK hR
  exact ⟨G', hG'n.trans (add_le_add_left (div_le_div_of_nonneg_right hRn ha.pos.le) _), hG'⟩

omit [Fintype ι] [DecidableEq ι] [mu.IsAddHaarMeasure] in
/-- The combination $`t \cdot G_1 + G_2` of elements of $`L^2(\Omega)` has norm at most
$`\|t\| \|G_1\| + \|G_2\|`, and is represented by the pointwise combination. -/
private theorem exists_norm_le_ae_eq_smul_add (t : ℝ) (G₁ G₂ : Lp ℝ 2 (mu.restrict Omega)) :
    ∃ G : Lp ℝ 2 (mu.restrict Omega), ‖G‖ ≤ ‖t‖ * ‖G₁‖ + ‖G₂‖ ∧
      (G : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => t • G₁ x + G₂ x := by
  refine ⟨t • G₁ + G₂, (norm_add_le _ _).trans_eq (by rw [norm_smul]), ?_⟩
  filter_upwards [Lp.coeFn_add (t • G₁) G₂, Lp.coeFn_smul t G₁] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply]

omit [DecidableEq ι] in
/-- *Second derivatives from the normal and the tangential ones.* Let $`\|e\| = 1` and $`0 \le M`.
Suppose that $`\partial_e u` has a weak derivative of $`L^2(\Omega)` norm at most {lean}`C` in the
direction {lean}`e`, and that for all {lean}`y` and every $`\tau` orthogonal to {lean}`e` the
derivative $`\partial_y u` has a weak derivative of $`L^2(\Omega)` norm at most $`\|y\| \|\tau\| M`
in the direction $`\tau`. Then for every {lean}`y` the derivative $`\partial_y u` has a weak
derivative of $`L^2(\Omega)` norm at most $`\|y\| (C + M)` in the direction {lean}`e`. -/
private theorem exists_norm_le_hasWeakLineDerivOn_inner_gradient_normal_of_tangential
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) {U : W1p mu Omega 2} {C M : ℝ} (hM : 0 ≤ M)
    {Gee : Lp ℝ 2 (mu.restrict Omega)} (hGeen : ‖Gee‖ ≤ C)
    (hGee : HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient U x, e⟫_ℝ) Gee e)
    (htan : ∀ y τ, ⟪τ, e⟫_ℝ = 0 → ∃ G : Lp ℝ 2 (mu.restrict Omega), ‖G‖ ≤ ‖y‖ * ‖τ‖ * M ∧
      HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient U x, y⟫_ℝ) G τ)
    (y : EuclideanSpace ℝ ι) :
    ∃ G : Lp ℝ 2 (mu.restrict Omega), ‖G‖ ≤ ‖y‖ * (C + M) ∧
      HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient U x, y⟫_ℝ) G e := by
  set Py := (ℝ ∙ e)ᗮ.starProjection y
  have hdec : y = ⟪y, e⟫_ℝ • e + Py := by
    rw [real_inner_comm]
    exact (inner_smul_add_starProjection_eq ℝ he y).symm
  -- `∂_e ∂_y u = ⟪y, e⟫ ∂_e ∂_e u + ∂_{P y} ∂_e u`, where weak derivatives commute.
  have hPy : ⟪Py, e⟫_ℝ = 0 := inner_starProjection_orthogonal_singleton_eq_zero ℝ e y
  have hPyn : ‖Py‖ ≤ ‖y‖ := Submodule.norm_starProjection_apply_le _ y
  obtain ⟨G₁, hG₁n, hG₁⟩ := htan e Py hPy
  have hsplit : ∀ x, ⟪y, e⟫_ℝ * ⟪W1p.gradient U x, e⟫_ℝ + ⟪W1p.gradient U x, Py⟫_ℝ =
      ⟪W1p.gradient U x, y⟫_ℝ := fun x => by
    conv_rhs => rw [hdec]
    rw [inner_add_right, real_inner_smul_right (W1p.gradient U x) e ⟪y, e⟫_ℝ]
  have hye : ‖⟪y, e⟫_ℝ‖ ≤ ‖y‖ := (norm_inner_le_norm y e).trans_eq (by rw [he, mul_one])
  have h1 : ‖G₁‖ ≤ ‖y‖ * M := hG₁n.trans (by
    rw [he, one_mul]
    exact mul_le_mul_of_nonneg_right hPyn hM)
  obtain ⟨G, hGn, hGae⟩ := exists_norm_le_ae_eq_smul_add ⟪y, e⟫_ℝ Gee G₁
  refine ⟨G, hGn.trans ?_, (((hGee.const_smul ⟪y, e⟫_ℝ).add
    (W1p.hasWeakLineDerivOn_inner_gradient_comm hG₁)).congr_ae
      (Eventually.of_forall hsplit)).congr_ae_deriv hGae.symm⟩
  calc ‖⟪y, e⟫_ℝ‖ * ‖Gee‖ + ‖G₁‖ ≤ ‖y‖ * C + ‖y‖ * M := by gcongr
    _ = _ := by ring

omit [DecidableEq ι] in
/-- *Second derivatives in every pair of directions.* Under the hypotheses of
{name}`exists_norm_le_hasWeakLineDerivOn_inner_gradient_normal_of_tangential`, for all {lean}`y` and
{lean}`w` the derivative $`\partial_y u` has a weak derivative of $`L^2(\Omega)` norm at most
$`\|y\| \|w\| (C + 2 M)` in the direction {lean}`w`: split {lean}`w` into its components along
{lean}`e` and orthogonal to {lean}`e`. -/
private theorem exists_norm_le_hasWeakLineDerivOn_inner_gradient_of_normal_of_tangential
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) {U : W1p mu Omega 2} {C M : ℝ} (hM : 0 ≤ M)
    {Gee : Lp ℝ 2 (mu.restrict Omega)} (hGeen : ‖Gee‖ ≤ C)
    (hGee : HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient U x, e⟫_ℝ) Gee e)
    (htan : ∀ y τ, ⟪τ, e⟫_ℝ = 0 → ∃ G : Lp ℝ 2 (mu.restrict Omega), ‖G‖ ≤ ‖y‖ * ‖τ‖ * M ∧
      HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient U x, y⟫_ℝ) G τ)
    (y w : EuclideanSpace ℝ ι) :
    ∃ G : Lp ℝ 2 (mu.restrict Omega), ‖G‖ ≤ ‖y‖ * ‖w‖ * (C + 2 * M) ∧
      HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient U x, y⟫_ℝ) G w := by
  set Pw := (ℝ ∙ e)ᗮ.starProjection w
  have hdec : ⟪w, e⟫_ℝ • e + Pw = w := by
    rw [real_inner_comm]
    exact inner_smul_add_starProjection_eq ℝ he w
  obtain ⟨G₁, hG₁n, hG₁⟩ :=
    exists_norm_le_hasWeakLineDerivOn_inner_gradient_normal_of_tangential he hM hGeen hGee htan y
  have hPw : ⟪Pw, e⟫_ℝ = 0 := inner_starProjection_orthogonal_singleton_eq_zero ℝ e w
  have hPwn : ‖Pw‖ ≤ ‖w‖ := Submodule.norm_starProjection_apply_le _ w
  obtain ⟨G₂, hG₂n, hG₂⟩ := htan y Pw hPw
  -- `∂_w = ⟪w, e⟫ ∂_e + ∂_{P w}`.
  have hw := (hG₁.smul_direction ⟪w, e⟫_ℝ).add_direction hG₂
  rw [hdec] at hw
  have hwe : ‖⟪w, e⟫_ℝ‖ ≤ ‖w‖ := (norm_inner_le_norm w e).trans_eq (by rw [he, mul_one])
  have h2 : ‖G₂‖ ≤ ‖y‖ * ‖w‖ * M :=
    hG₂n.trans (by gcongr)
  obtain ⟨G, hGn, hGae⟩ := exists_norm_le_ae_eq_smul_add ⟪w, e⟫_ℝ G₁ G₂
  refine ⟨G, hGn.trans ?_, hw.congr_ae_deriv hGae.symm⟩
  calc ‖⟪w, e⟫_ℝ‖ * ‖G₁‖ + ‖G₂‖ ≤ ‖w‖ * (‖y‖ * (C + M)) + ‖y‖ * ‖w‖ * M := by gcongr
    _ = _ := by ring

/-- The constant of the global $`H^2` estimate: with $`M = (F + \mathit{Kg}) / \lambda`, the bound
of the normal second derivative plus $`2 M` is at most $`(n + 2)^2 (1 + \Lambda / \lambda) M`. -/
private theorem add_two_mul_le_sq_mul {N lam Lam F Kg : ℝ} (hN : 0 ≤ N) (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) (hF : 0 ≤ F) (hKg : 0 ≤ Kg) :
    (F + N * (N + 1) * (Lam * ((F + Kg) / lam) + Kg)) / lam + Lam * Kg / lam ^ 2 +
        2 * ((F + Kg) / lam) ≤ (N + 2) ^ 2 * (1 + Lam / lam) * ((F + Kg) / lam) := by
  set M := (F + Kg) / lam
  set L := Lam / lam
  have hM : 0 ≤ M := by positivity
  have hL : 0 ≤ L := by positivity
  have hlM : lam * M = F + Kg := mul_div_cancel₀ _ hlam.ne'
  have hLl : L * lam = Lam := div_mul_cancel₀ _ hlam.ne'
  -- `F ≤ λ M` and `K g ≤ λ M`, so the first two terms are at most `M + n (n + 1) (L + 1) M` and
  -- `L M`.
  have h1 : (F + N * (N + 1) * (Lam * M + Kg)) / lam ≤ M + N * (N + 1) * (L + 1) * M := by
    rw [div_le_iff₀ hlam]
    have h3 : N * (N + 1) * (Lam * M + Kg) ≤ N * (N + 1) * (Lam * M + lam * M) := by
      gcongr
      linarith
    have h4 : (M + N * (N + 1) * (L + 1) * M) * lam =
        lam * M + N * (N + 1) * (Lam * M + lam * M) := by rw [← hLl]; ring
    rw [h4]
    linarith
  have h2 : Lam * Kg / lam ^ 2 ≤ L * M := by
    rw [div_le_iff₀ (by positivity)]
    calc Lam * Kg ≤ Lam * (lam * M) := by gcongr; linarith
      _ = L * M * lam ^ 2 := by rw [← hLl]; ring
  nlinarith [mul_nonneg (mul_nonneg hN hM) (_root_.add_nonneg hL zero_le_one)]

/-- *The global $`H^2` estimate up to the boundary.* Let $`\nu \ne 0` and let $`\Omega` be mapped
into itself by every translation orthogonal to {lean}`ν`, as a half-space
$`\{x \mid c < \langle x, \nu \rangle\}` or a slab is. Let {lean}`a` be uniformly elliptic and
bounded on $`\Omega` with constants $`\lambda` and $`\Lambda`, with $`x \mapsto a(x)`
{lean}`K`-Lipschitz on $`\Omega` as a bilinear form, and let $`u \in H^1_0(\Omega)` be a weak
solution of $`-\partial_i(a^{ij} \partial_j u) = f` with $`f \in L^2(\Omega)`. Then for all
{lean}`y` and {lean}`w` the derivative $`\partial_y u = \langle \nabla u, y \rangle` has a weak
derivative $`\partial_w \partial_y u` in the direction {lean}`w` that lies in $`L^2(\Omega)`, with

$`\|\partial_w \partial_y u\|_{L^2(\Omega)} \le (n + 2)^2 (1 + \Lambda / \lambda) \|y\| \|w\| (\|f\|_{L^2(\Omega)} + K \|\nabla u\|_{L^2(\Omega)}) / \lambda`,

where $`n` is the dimension. The estimate is global on $`\Omega`, up to the boundary, and its
constant depends only on $`n`, $`\lambda` and $`\Lambda`; no regularity of $`\partial\Omega` is
assumed. On the whole space it is
{name}`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith`,
with a better constant. -/
theorem UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_mapsTo (hν : ν ≠ 0)
    (hΩ : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) Omega Omega)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (y w : EuclideanSpace ℝ ι) :
    ∃ G : Lp ℝ 2 (mu.restrict Omega),
      ‖G‖ ≤ (Fintype.card ι + 2) ^ 2 * (1 + Lam / lam) *
          (‖y‖ * (‖w‖ * (‖f‖ + K * ‖W1p.gradient (u : W1p mu Omega 2)‖) / lam)) ∧
        HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient (u : W1p mu Omega 2) x, y⟫_ℝ) G w := by
  set U : W1p mu Omega 2 := (u : W1p mu Omega 2)
  set M : ℝ := (‖f‖ + K * ‖W1p.gradient U‖) / lam
  have hlam := ha.pos
  have hKg : 0 ≤ (K : ℝ) * ‖W1p.gradient U‖ := by positivity
  have hM : 0 ≤ M := by positivity
  -- The unit normal `e`; the directions orthogonal to `e` are those orthogonal to `ν`.
  set e : EuclideanSpace ℝ ι := ‖ν‖⁻¹ • ν
  have he : ‖e‖ = 1 := norm_smul_inv_norm hν
  have heν : ∀ τ, ⟪τ, e⟫_ℝ = 0 → ⟪τ, ν⟫_ℝ = 0 := fun τ hτ => by
    rw [real_inner_smul_right] at hτ
    exact (mul_eq_zero.1 hτ).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hν))
  -- Tangential directions: the difference-quotient estimate.
  have htan : ∀ y τ, ⟪τ, e⟫_ℝ = 0 → ∃ G : Lp ℝ 2 (mu.restrict Omega), ‖G‖ ≤ ‖y‖ * ‖τ‖ * M ∧
      HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient U x, y⟫_ℝ) G τ := fun y τ hτ => by
    obtain ⟨G, hGn, hG⟩ :=
      ha.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzOnWith_of_mapsTo
        (hΩ τ (heν τ hτ)) hK hu y
    exact ⟨G, hGn.trans_eq (by simp only [M, U]; ring), hG⟩
  -- The normal direction: the equation and ellipticity.
  obtain ⟨Gee, hGeen, hGee⟩ := exists_norm_le_hasWeakLineDerivOn_inner_gradient_normal he ha hK
    hu.energyFormH1_ofTestFunctionₗ hM htan
  -- Every pair of directions.
  obtain ⟨G, hGn, hG⟩ :=
    exists_norm_le_hasWeakLineDerivOn_inner_gradient_of_normal_of_tangential he hM hGeen hGee
      htan y w
  refine ⟨G, hGn.trans ?_, hG⟩
  have hC := add_two_mul_le_sq_mul (N := Fintype.card ι) (by positivity) hlam ha.upper_nonneg
    (norm_nonneg f) hKg
  calc ‖y‖ * ‖w‖ * (_ + 2 * M) ≤ ‖y‖ * ‖w‖ *
        ((Fintype.card ι + 2) ^ 2 * (1 + Lam / lam) * M) := by gcongr
    _ = _ := by simp only [M]; ring

/-- The second-order Sobolev norm on a tangentially invariant open set is controlled by
the first-order norm and scalar forcing. The constant sums the bounds for Hessian entries. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_of_mapsTo (hν : ν ≠ 0)
    (hΩ : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) Omega Omega)
    (ha : UniformlyEllipticOn Omega a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) :
    ∃ U : Wkp mu Omega 2 2, Wkp.lowerOrder 1 U = (u : W1p mu Omega 2) ∧
      ‖U‖ ≤ ‖u‖ + (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 2) ^ 2 *
        (1 + Lam / lam) * ((‖f‖ + K * ‖u‖) / lam) := by
  let b := EuclideanSpace.basisFun ι ℝ
  choose G hGnorm hG using fun i j =>
    ha.exists_norm_le_hasWeakLineDerivOn_gradient_of_mapsTo hν hΩ hK hu (b j) (b i)
  obtain ⟨U, hU⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn
    (u : W1p mu Omega 2) b fun i j => ⟨G i j, hG i j⟩
  have hHess := Wkp.norm_iteratedGradient_one_le_sum U b (g := G) (by simpa only [hU] using hG)
  have hlam := ha.pos
  have hLam : 0 ≤ Lam := hlam.le.trans ha.le
  have hentry (i j : ι) : ‖G i j‖ ≤ (Fintype.card ι + 2) ^ 2 * (1 + Lam / lam) *
      ((‖f‖ + K * ‖u‖) / lam) := by
    refine (hGnorm i j).trans ?_
    have hb (k : ι) : ‖b k‖ = 1 := by simp [b]
    rw [hb, hb, one_mul, one_mul]
    gcongr
    exact W1p.norm_gradient_le _
  refine ⟨U, hU, ?_⟩
  calc
    ‖U‖ ≤ ‖Wkp.lowerOrder 1 U‖ + ‖Wkp.iteratedGradient 1 U‖ :=
      Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 U
    _ ≤ ‖u‖ + ∑ i, ∑ j, ‖G i j‖ := by
      rw [hU]
      exact add_le_add_right hHess _
    _ ≤ _ := by
      refine add_le_add_right ((Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hentry i j).trans_eq ?_) _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- *$`H^2` regularity up to the boundary.* Let $`\nu \ne 0` and let $`\Omega` be mapped into itself
by every translation orthogonal to {lean}`ν`, as a half-space
$`\{x \mid c < \langle x, \nu \rangle\}` or a slab is. Let {lean}`a` be uniformly elliptic and
bounded on $`\Omega`, with $`x \mapsto a(x)` Lipschitz on $`\Omega` as a bilinear form, and let
$`u \in H^1_0(\Omega)` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = f` with
$`f \in L^2(\Omega)`, that is, of the Dirichlet problem with zero boundary values. Then {lean}`u` is
the first-order part of an element of $`W^{2,2}(\Omega)`: its second weak derivatives lie in
$`L^2(\Omega)` up to the boundary. The quantitative form is
{name}`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_of_mapsTo`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_of_mapsTo (hν : ν ≠ 0)
    (hΩ : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) Omega Omega)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) :
    ∃ U : Wkp mu Omega 2 2, Wkp.lowerOrder 1 U = (u : W1p mu Omega 2) :=
  (ha.exists_lowerOrder_eq_and_norm_le_of_mapsTo hν hΩ hK hu).imp fun _ h => h.1

/-- *The global $`H^2` estimate up to the boundary of a half-space.* Let
$`\Omega = \{x \mid c < \langle x, \nu \rangle\}` with $`\nu \ne 0`, let {lean}`a` be uniformly
elliptic and bounded on $`\Omega` with constants $`\lambda` and $`\Lambda`, with $`x \mapsto a(x)`
{lean}`K`-Lipschitz on $`\Omega` as a bilinear form, and let $`u \in H^1_0(\Omega)` be a weak
solution of $`-\partial_i(a^{ij} \partial_j u) = f` with $`f \in L^2(\Omega)`. Then for all
{lean}`y` and {lean}`w` the derivative $`\partial_y u = \langle \nabla u, y \rangle` has a weak
derivative $`\partial_w \partial_y u` in the direction {lean}`w` that lies in $`L^2(\Omega)`, with

$`\|\partial_w \partial_y u\|_{L^2(\Omega)} \le (n + 2)^2 (1 + \Lambda / \lambda) \|y\| \|w\| (\|f\|_{L^2(\Omega)} + K \|\nabla u\|_{L^2(\Omega)}) / \lambda`,

where $`n` is the dimension. This is the half-space case of
{name}`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_mapsTo`. -/
theorem UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_halfSpace (hν : ν ≠ 0)
    (hΩ : ∀ x, x ∈ Omega ↔ c < ⟪x, ν⟫_ℝ)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (y w : EuclideanSpace ℝ ι) :
    ∃ G : Lp ℝ 2 (mu.restrict Omega),
      ‖G‖ ≤ (Fintype.card ι + 2) ^ 2 * (1 + Lam / lam) *
          (‖y‖ * (‖w‖ * (‖f‖ + K * ‖W1p.gradient (u : W1p mu Omega 2)‖) / lam)) ∧
        HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient (u : W1p mu Omega 2) x, y⟫_ℝ) G w :=
  ha.exists_norm_le_hasWeakLineDerivOn_gradient_of_mapsTo hν
    (fun _ hτ => TauCeti.mapsTo_add_smul_of_halfSpace hΩ hτ) hK hu y w

/-- Second-order Sobolev norm control on a half-space. The first-order part is exactly the
original weak solution, and the norm bound depends on its norm and the scalar forcing norm. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_of_halfSpace (hν : ν ≠ 0)
    (hΩ : ∀ x, x ∈ Omega ↔ c < ⟪x, ν⟫_ℝ)
    (ha : UniformlyEllipticOn Omega a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) :
    ∃ U : Wkp mu Omega 2 2, Wkp.lowerOrder 1 U = (u : W1p mu Omega 2) ∧
      ‖U‖ ≤ ‖u‖ + (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 2) ^ 2 *
        (1 + Lam / lam) * ((‖f‖ + K * ‖u‖) / lam) :=
  ha.exists_lowerOrder_eq_and_norm_le_of_mapsTo hν
    (fun _ hτ => TauCeti.mapsTo_add_smul_of_halfSpace hΩ hτ) hK hu

/-- *$`H^2` regularity up to the boundary of a half-space.* Let
$`\Omega = \{x \mid c < \langle x, \nu \rangle\}` with $`\nu \ne 0`, let {lean}`a` be uniformly
elliptic and bounded on $`\Omega`, with $`x \mapsto a(x)` Lipschitz on $`\Omega` as a bilinear form,
and let $`u \in H^1_0(\Omega)` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = f` with
$`f \in L^2(\Omega)`, that is, of the Dirichlet problem with zero boundary values. Then {lean}`u` is
the first-order part of an element of $`W^{2,2}(\Omega)`: its second weak derivatives lie in
$`L^2(\Omega)` up to the boundary. This is the half-space case of
{name}`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_mapsTo`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_of_halfSpace (hν : ν ≠ 0)
    (hΩ : ∀ x, x ∈ Omega ↔ c < ⟪x, ν⟫_ℝ)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) :
    ∃ U : Wkp mu Omega 2 2, Wkp.lowerOrder 1 U = (u : W1p mu Omega 2) :=
  (ha.exists_lowerOrder_eq_and_norm_le_of_halfSpace hν hΩ hK hu).imp fun _ h => h.1

omit [DecidableEq ι] in
/-- The forcing term
$`g + \sum_{ij} (\partial_i \partial_\tau a^{ij} \partial_j u + \partial_\tau a^{ij} \partial_i \partial_j u)`
of the equation differentiated along {lean}`τ` lies in $`L^2(\Omega)` when the first two derivatives
of the coefficients are bounded on $`\Omega`, given by the Lipschitz bounds on {lean}`a` and on the
first derivatives of its entries. Here $`\partial_i \partial_j u` is
$`\langle \nabla(D(j)), e_i \rangle` for given $`D j \in H^1(\Omega)`. -/
private theorem memLp_add_sum_sum_fderiv_mul_inner_gradient
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Omega) {K' : ℝ≥0}
    (hK' : ∀ i j, LipschitzOnWith K' (fun x => fderiv ℝ (fun y => a y i j) x) Omega)
    (g : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2) (D : ι → W1p mu Omega 2)
    (τ : EuclideanSpace ℝ ι) :
    MemLp (fun x => g x + ∑ i, ∑ j,
      (fderiv ℝ (fun y => fderiv ℝ (fun z => a z i j) y τ) x (EuclideanSpace.basisFun ι ℝ i) *
          ⟪W1p.gradient u x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ +
        fderiv ℝ (fun y => a y i j) x τ * ⟪W1p.gradient (D j) x, EuclideanSpace.basisFun ι ℝ i⟫_ℝ))
      2 (mu.restrict Omega) := by
  classical
  set b := EuclideanSpace.basisFun ι ℝ
  have hΩm : MeasurableSet (Omega : Set (EuclideanSpace ℝ ι)) := Omega.isOpen.measurableSet
  -- A coefficient continuous and bounded on `Ω` times an `L²(Ω)` function lies in `L²(Ω)`.
  have hmul : ∀ {c h : EuclideanSpace ℝ ι → ℝ} (M : ℝ), ContinuousOn c Omega →
      (∀ x ∈ Omega, ‖c x‖ ≤ M) → MemLp h 2 (mu.restrict Omega) →
      MemLp (fun x => c x * h x) 2 (mu.restrict Omega) := fun M hc hcM hh =>
    hh.of_le_mul ((hc.aestronglyMeasurable hΩm).mul hh.aestronglyMeasurable)
      ((ae_restrict_mem hΩm).mono fun x hx => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hcM x hx) (norm_nonneg _))
  -- The entries of `a` are `K`-Lipschitz on `Ω`, and their first derivatives `K'`-Lipschitz.
  have hentry : ∀ i j, LipschitzOnWith K (fun x => a x i j) Omega :=
    lipschitzOnWith_apply_apply_of_matrixBilinearForm hK
  have hd1 : ∀ i j, ∀ x ∈ Omega, ‖fderiv ℝ (fun y => a y i j) x τ‖ ≤ K * ‖τ‖ :=
    fun i j x hx => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitzOn ℝ (Omega.isOpen.mem_nhds hx) (hentry i j))
      (norm_nonneg τ))
  have hd2 : ∀ i j, ∀ x ∈ Omega, ‖fderiv ℝ (fun y => fderiv ℝ (fun z => a z i j) y τ) x (b i)‖ ≤
      ‖ContinuousLinearMap.apply ℝ ℝ τ‖₊ * K' := fun i j x hx => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [b.orthonormal.1 i, mul_one]
    exact norm_fderiv_le_of_lipschitzOn ℝ (Omega.isOpen.mem_nhds hx)
      ((ContinuousLinearMap.apply ℝ ℝ τ).lipschitzWith.comp_lipschitzOnWith (hK' i j))
  -- The derivatives of the coefficients are continuous on `Ω`.
  have hc1 : ∀ i j, ContinuousOn (fun x => fderiv ℝ (fun y => a y i j) x τ) Omega := fun i j =>
    ((hsmooth i j).continuousOn_fderiv_of_isOpen Omega.isOpen (by simp)).clm_apply
      continuousOn_const
  have hc2 : ∀ i j,
      ContinuousOn (fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => a z i j) y τ) x (b i))
        Omega := fun i j =>
    ((((hsmooth i j).fderiv_of_isOpen (m := ∞) Omega.isOpen (by simp)).clm_apply
      contDiffOn_const).continuousOn_fderiv_of_isOpen Omega.isOpen (by simp)).clm_apply
        continuousOn_const
  refine (Lp.memLp g).add (memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
    (hmul _ (hc2 i j) (hd2 i j) ((Lp.memLp _).inner_const _)).add
      (hmul _ (hc1 i j) (hd1 i j) ((Lp.memLp _).inner_const _)))

omit [DecidableEq ι] in
/-- *The differentiated equation has forcing in $`L^2(\Omega)`.* Let {lean}`a` have entries smooth
on $`\Omega`, $`x \mapsto a(x)` Lipschitz on $`\Omega` as a bilinear form and the first derivatives
of its entries Lipschitz on $`\Omega`, and let $`u \in H^1_0(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) = f`. Suppose that the first derivatives $`\partial_j u = D(j)`
lie in $`H^1(\Omega)`, and that along a direction {lean}`e` the derivative $`\partial_e u = d` lies
in $`H^1(\Omega)` and $`f \in L^2(\Omega)` has a weak derivative $`g \in L^2(\Omega)`. Then
{lean}`d` solves $`-\partial_i(a^{ij} \partial_j d) = F` against test functions, for some
$`F \in L^2(\Omega)`. No boundary condition on {lean}`d` is needed. -/
private theorem exists_forall_energyFormH1_ofTestFunctionₗ_eq_of_hasWeakLineDerivOn
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Omega) {K' : ℝ≥0}
    (hK' : ∀ i j, LipschitzOnWith K' (fun x => fderiv ℝ (fun y => a y i j) x) Omega)
    {f g : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) {D : ι → W1p mu Omega 2}
    (hD : ∀ j, HasWeakLineDerivOn mu Omega (W1p.value (u : W1p mu Omega 2)) (W1p.value (D j))
      (EuclideanSpace.basisFun ι ℝ j))
    {e : EuclideanSpace ℝ ι} {d : W1p mu Omega 2}
    (hd : HasWeakLineDerivOn mu Omega (W1p.value (u : W1p mu Omega 2)) (W1p.value d) e)
    (hf : HasWeakLineDerivOn mu Omega f g e) :
    ∃ F : Lp ℝ 2 (mu.restrict Omega), ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ mu Omega 2 φ) = ∫ x in Omega, F x * φ x ∂mu := by
  have hF := memLp_add_sum_sum_fderiv_mul_inner_gradient hK hsmooth hK' g (u : W1p mu Omega 2) D e
  refine ⟨hF.toLp _, fun φ => ?_⟩
  rw [energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn
    (fun i j => (hsmooth i j).of_le (by simp)) hu.energyFormH1_ofTestFunctionₗ hd hD hf φ]
  exact integral_congr_ae (hF.coeFn_toLp.mono fun x hx => congrArg (· * φ x) hx.symm)

/-- *First derivatives lie in $`H^1(\Omega)`.* Under the hypotheses of
{name}`UniformlyEllipticOn.exists_lowerOrder_eq_of_mapsTo`, for every direction {lean}`v` the weak
derivative $`\partial_v u` of the solution $`u \in H^1_0(\Omega)` exists and lies in $`H^1(\Omega)`,
since $`u \in H^2(\Omega)`. -/
theorem UniformlyEllipticOn.exists_hasWeakLineDerivOn_w1p_of_mapsTo (hν : ν ≠ 0)
    (hΩ : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) Omega Omega)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (v : EuclideanSpace ℝ ι) :
    ∃ d : W1p mu Omega 2,
      HasWeakLineDerivOn mu Omega (W1p.value (u : W1p mu Omega 2)) (W1p.value d) v := by
  obtain ⟨U, hU⟩ := ha.exists_lowerOrder_eq_of_mapsTo hν hΩ hK hu
  obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value 1 U v
  rw [Wkp.value_succ, hU, Wkp.value_one, Wkp.value_one (u : W1p mu Omega 2)] at hd
  exact ⟨d, hd⟩

/-- *First derivatives lie in $`H^1` up to the boundary of a half-space.* Let
$`\Omega = \{x \mid c < \langle x, \nu \rangle\}` with $`\nu \ne 0`, let {lean}`a` be uniformly
elliptic and bounded on $`\Omega`, with $`x \mapsto a(x)` Lipschitz on $`\Omega` as a bilinear form,
and let $`u \in H^1_0(\Omega)` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = f` with
$`f \in L^2(\Omega)`. Then for every direction {lean}`v`, normal ones included, the weak derivative
$`\partial_v u` exists and lies in $`H^1(\Omega)`. This is the half-space case of
{name}`TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_w1p_of_mapsTo`.
-/
theorem UniformlyEllipticOn.exists_hasWeakLineDerivOn_w1p_of_halfSpace (hν : ν ≠ 0)
    (hΩ : ∀ x, x ∈ Omega ↔ c < ⟪x, ν⟫_ℝ)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (v : EuclideanSpace ℝ ι) :
    ∃ d : W1p mu Omega 2,
      HasWeakLineDerivOn mu Omega (W1p.value (u : W1p mu Omega 2)) (W1p.value d) v :=
  ha.exists_hasWeakLineDerivOn_w1p_of_mapsTo hν
    (fun _ hτ => TauCeti.mapsTo_add_smul_of_halfSpace hΩ hτ) hK hu v

/-- *Tangential derivatives have zero boundary values.* Let $`\nu \ne 0` and let $`\Omega` be convex
and mapped into itself by every translation orthogonal to {lean}`ν`, as a half-space
$`\{x \mid c < \langle x, \nu \rangle\}` or a slab is. Let {lean}`a` be uniformly elliptic and
bounded on $`\Omega`, with $`x \mapsto a(x)` Lipschitz on $`\Omega` as a bilinear form, and let
$`u \in H^1_0(\Omega)` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = f` with
$`f \in L^2(\Omega)`. Then for every tangential direction {lean}`τ`, orthogonal to {lean}`ν`, the
weak derivative $`\partial_\tau u` exists and lies in $`H^1_0(\Omega)`.
-/
theorem UniformlyEllipticOn.exists_hasWeakLineDerivOn_of_mapsTo (hν : ν ≠ 0)
    (hΩc : Convex ℝ (Omega : Set (EuclideanSpace ℝ ι)))
    (hΩ : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) Omega Omega)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) {τ : EuclideanSpace ℝ ι} (hτ : ⟪τ, ν⟫_ℝ = 0) :
    ∃ w : W1p0 mu Omega 2, HasWeakLineDerivOn mu Omega (W1p.value (u : W1p mu Omega 2))
      (W1p.value (w : W1p mu Omega 2)) τ := by
  set b := EuclideanSpace.basisFun ι ℝ
  -- `u ∈ H²(Ω)`, so its first derivatives lie in `H¹(Ω)`.
  have hder := ha.exists_hasWeakLineDerivOn_w1p_of_mapsTo hν hΩ hK hu
  choose D hD using fun j => hder (b j)
  obtain ⟨d, hd⟩ := hder τ
  -- The difference quotients along `τ` lie in `H¹₀(Ω)` and converge to `∂_τ u` in `H¹(Ω)`.
  exact ⟨⟨d, W1p.mem_w1p0Submodule_of_hasWeakLineDerivOn (by simp) hΩc (hΩ τ hτ) b u.property
    hD hd⟩, hd⟩

/-- *Tangential derivatives have zero boundary values on a half-space.* Let
$`\Omega = \{x \mid c < \langle x, \nu \rangle\}` with $`\nu \ne 0`, let {lean}`a` be uniformly
elliptic and bounded on $`\Omega`, with $`x \mapsto a(x)` Lipschitz on $`\Omega` as a bilinear form,
and let $`u \in H^1_0(\Omega)` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = f` with
$`f \in L^2(\Omega)`. Then for every {lean}`τ` parallel to the boundary hyperplane, the weak
derivative $`\partial_\tau u` exists and lies in $`H^1_0(\Omega)`. This is the half-space case of
{name}`TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_of_mapsTo`.
-/
theorem UniformlyEllipticOn.exists_hasWeakLineDerivOn_of_halfSpace (hν : ν ≠ 0)
    (hΩ : ∀ x, x ∈ Omega ↔ c < ⟪x, ν⟫_ℝ)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) {τ : EuclideanSpace ℝ ι} (hτ : ⟪τ, ν⟫_ℝ = 0) :
    ∃ w : W1p0 mu Omega 2, HasWeakLineDerivOn mu Omega (W1p.value (u : W1p mu Omega 2))
      (W1p.value (w : W1p mu Omega 2)) τ :=
  ha.exists_hasWeakLineDerivOn_of_mapsTo hν (TauCeti.convex_of_halfSpace hΩ)
    (fun _ hτ => TauCeti.mapsTo_add_smul_of_halfSpace hΩ hτ) hK hu hτ

/-- *The tangential derivative solves the differentiated Dirichlet problem.* Let $`\nu \ne 0` and
let $`\Omega` be convex and mapped into itself by every translation orthogonal to {lean}`ν`, as a
half-space $`\{x \mid c < \langle x, \nu \rangle\}` or a slab is. Let {lean}`a` be uniformly
elliptic and bounded on $`\Omega`, with entries smooth on $`\Omega`, $`x \mapsto a(x)` Lipschitz on
$`\Omega` as a bilinear form and the first derivatives of its entries Lipschitz on $`\Omega`. Let
$`u \in H^1_0(\Omega)` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = f`, and let
{lean}`τ` be orthogonal to {lean}`ν`, a tangential direction, along which $`f \in L^2(\Omega)` has a
weak derivative in $`L^2(\Omega)`. Then the weak derivative $`\partial_\tau u` lies in
$`H^1_0(\Omega)` and is itself a weak solution of a Dirichlet problem
$`-\partial_i(a^{ij} \partial_j(\partial_\tau u)) = F` for some $`F \in L^2(\Omega)`. No regularity
of $`\partial\Omega` is assumed. -/
theorem UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_isWeakSolutionDirichlet_of_mapsTo
    (hν : ν ≠ 0) (hΩc : Convex ℝ (Omega : Set (EuclideanSpace ℝ ι)))
    (hΩ : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) Omega Omega)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Omega) {K' : ℝ≥0}
    (hK' : ∀ i j, LipschitzOnWith K' (fun x => fderiv ℝ (fun y => a y i j) x) Omega)
    {f g : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) {τ : EuclideanSpace ℝ ι} (hτ : ⟪τ, ν⟫_ℝ = 0)
    (hf : HasWeakLineDerivOn mu Omega f g τ) :
    ∃ (w : W1p0 mu Omega 2) (F : Lp ℝ 2 (mu.restrict Omega)),
      HasWeakLineDerivOn mu Omega (W1p.value (u : W1p mu Omega 2)) (W1p.value (w : W1p mu Omega 2))
        τ ∧ IsWeakSolutionDirichlet a 0 0 F w := by
  set b := EuclideanSpace.basisFun ι ℝ
  have hΩm : MeasurableSet (Omega : Set (EuclideanSpace ℝ ι)) := Omega.isOpen.measurableSet
  -- `u ∈ H²(Ω)`, so its first derivatives lie in `H¹(Ω)`.
  have hder := ha.exists_hasWeakLineDerivOn_w1p_of_mapsTo hν hΩ hK hu
  choose D hD using fun j => hder (b j)
  -- The tangential derivative has zero boundary values.
  obtain ⟨w, hw⟩ := ha.exists_hasWeakLineDerivOn_of_mapsTo hν hΩc hΩ hK hu hτ
  -- `w` solves the differentiated equation, with forcing in `L²(Ω)`.
  obtain ⟨F, hF⟩ :=
    exists_forall_energyFormH1_ofTestFunctionₗ_eq_of_hasWeakLineDerivOn hK hsmooth hK' hu hD hw hf
  refine ⟨w, F, hw, ?_⟩
  -- Bounded coefficients make the energy form continuous, so testing against test functions
  -- suffices.
  have hcoeff := memLp_energyIntegrand_of_bounds (mu := mu) (Omega := Omega) (b := 0) (c := 0)
    (beta := 0) (gamma := 0) ha.upper_nonneg
    (ContinuousOn.aestronglyMeasurable (β := ι → ι → ℝ) (continuousOn_pi.2 fun i =>
      continuousOn_pi.2 fun j => (hsmooth i j).continuousOn) hΩm)
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x hx => ha.upper_bound hx) (fun _ _ => by simp) (fun _ _ => by simp)
  exact (isWeakSolutionDirichlet_iff_forall_testFunction hcoeff _ _).2 hF

/-- *The tangential derivative solves the differentiated Dirichlet problem on a half-space.* Let
$`\Omega = \{x \mid c < \langle x, \nu \rangle\}` with $`\nu \ne 0`, let {lean}`a` be uniformly
elliptic and bounded on $`\Omega`, with entries smooth on $`\Omega`, $`x \mapsto a(x)` Lipschitz on
$`\Omega` as a bilinear form and the first derivatives of its entries Lipschitz on $`\Omega`, and
let $`u \in H^1_0(\Omega)` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = f`. If
{lean}`τ` is parallel to the boundary hyperplane and $`f \in L^2(\Omega)` has a weak derivative in
$`L^2(\Omega)` along {lean}`τ`, then $`\partial_\tau u \in H^1_0(\Omega)` is a weak solution of
$`-\partial_i(a^{ij} \partial_j(\partial_\tau u)) = F` for some $`F \in L^2(\Omega)`. This is the
half-space case of
{name}`TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_isWeakSolutionDirichlet_of_mapsTo`.
-/
theorem UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_isWeakSolutionDirichlet_of_halfSpace
    (hν : ν ≠ 0) (hΩ : ∀ x, x ∈ Omega ↔ c < ⟪x, ν⟫_ℝ)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Omega) {K' : ℝ≥0}
    (hK' : ∀ i j, LipschitzOnWith K' (fun x => fderiv ℝ (fun y => a y i j) x) Omega)
    {f g : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) {τ : EuclideanSpace ℝ ι} (hτ : ⟪τ, ν⟫_ℝ = 0)
    (hf : HasWeakLineDerivOn mu Omega f g τ) :
    ∃ (w : W1p0 mu Omega 2) (F : Lp ℝ 2 (mu.restrict Omega)),
      HasWeakLineDerivOn mu Omega (W1p.value (u : W1p mu Omega 2)) (W1p.value (w : W1p mu Omega 2))
        τ ∧ IsWeakSolutionDirichlet a 0 0 F w :=
  ha.exists_hasWeakLineDerivOn_and_isWeakSolutionDirichlet_of_mapsTo hν
    (TauCeti.convex_of_halfSpace hΩ) (fun _ hτ => TauCeti.mapsTo_add_smul_of_halfSpace hΩ hτ) hK
    hsmooth hK' hu hτ hf

/-- *Third derivatives with a tangential direction.* Under the hypotheses of
{name}`TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_isWeakSolutionDirichlet_of_mapsTo`,
the weak derivative $`\partial_\tau u \in H^1_0(\Omega)` of the solution along a tangential
direction {lean}`τ` has second weak derivatives in $`L^2(\Omega)` up to the boundary: for all $`y`
and $`z`, $`\partial_y \partial_\tau u = \langle \nabla(\partial_\tau u), y \rangle` has a weak
derivative in the direction $`z` that lies in $`L^2(\Omega)`. These are the third derivatives of
{lean}`u` with at least one tangential direction. -/
theorem UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_hasWeakLineDerivOn_gradient_of_mapsTo
    (hν : ν ≠ 0) (hΩc : Convex ℝ (Omega : Set (EuclideanSpace ℝ ι)))
    (hΩ : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) Omega Omega)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Omega) {K' : ℝ≥0}
    (hK' : ∀ i j, LipschitzOnWith K' (fun x => fderiv ℝ (fun y => a y i j) x) Omega)
    {f g : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) {τ : EuclideanSpace ℝ ι} (hτ : ⟪τ, ν⟫_ℝ = 0)
    (hf : HasWeakLineDerivOn mu Omega f g τ) :
    ∃ w : W1p0 mu Omega 2,
      HasWeakLineDerivOn mu Omega (W1p.value (u : W1p mu Omega 2)) (W1p.value (w : W1p mu Omega 2))
        τ ∧ ∀ y z : EuclideanSpace ℝ ι, ∃ G : Lp ℝ 2 (mu.restrict Omega),
          HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient (w : W1p mu Omega 2) x, y⟫_ℝ)
            G z := by
  obtain ⟨w, _F, hw, hwsol⟩ := ha.exists_hasWeakLineDerivOn_and_isWeakSolutionDirichlet_of_mapsTo
    hν hΩc hΩ hK hsmooth hK' hu hτ hf
  exact ⟨w, hw, fun y z =>
    (ha.exists_norm_le_hasWeakLineDerivOn_gradient_of_mapsTo hν hΩ hK hwsol y z).imp
      fun _ h => h.2⟩

/-- *Third derivatives with a tangential direction up to the boundary of a half-space.* Let
$`\Omega = \{x \mid c < \langle x, \nu \rangle\}` with $`\nu \ne 0`, let {lean}`a` be uniformly
elliptic and bounded on $`\Omega`, with entries smooth on $`\Omega`, $`x \mapsto a(x)` Lipschitz on
$`\Omega` as a bilinear form and the first derivatives of its entries Lipschitz on $`\Omega`, and
let $`u \in H^1_0(\Omega)` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = f`. If
{lean}`τ` is parallel to the boundary hyperplane and $`f \in L^2(\Omega)` has a weak derivative
$`g \in L^2(\Omega)` along {lean}`τ`, then $`\partial_\tau u \in H^1_0(\Omega)` and its second weak
derivatives lie in $`L^2(\Omega)`. This is the half-space case of
{name}`UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_hasWeakLineDerivOn_gradient_of_mapsTo`.
-/
theorem UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_hasWeakLineDerivOn_gradient_of_halfSpace
    (hν : ν ≠ 0) (hΩ : ∀ x, x ∈ Omega ↔ c < ⟪x, ν⟫_ℝ)
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Omega) {K' : ℝ≥0}
    (hK' : ∀ i j, LipschitzOnWith K' (fun x => fderiv ℝ (fun y => a y i j) x) Omega)
    {f g : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) {τ : EuclideanSpace ℝ ι} (hτ : ⟪τ, ν⟫_ℝ = 0)
    (hf : HasWeakLineDerivOn mu Omega f g τ) :
    ∃ w : W1p0 mu Omega 2,
      HasWeakLineDerivOn mu Omega (W1p.value (u : W1p mu Omega 2)) (W1p.value (w : W1p mu Omega 2))
        τ ∧ ∀ y z : EuclideanSpace ℝ ι, ∃ G : Lp ℝ 2 (mu.restrict Omega),
          HasWeakLineDerivOn mu Omega (fun x => ⟪W1p.gradient (w : W1p mu Omega 2) x, y⟫_ℝ)
            G z :=
  ha.exists_hasWeakLineDerivOn_and_hasWeakLineDerivOn_gradient_of_mapsTo hν
    (TauCeti.convex_of_halfSpace hΩ) (fun _ hτ => TauCeti.mapsTo_add_smul_of_halfSpace hΩ hτ) hK
    hsmooth hK' hu hτ hf

end PDE

end TauCeti
