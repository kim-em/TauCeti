/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard Hermitian metric and the flat complex Laplacian

On a complex inner product space $`V`, regarded as a complex manifold modelled on itself, the
*standard Hermitian metric* {forward}`TauCeti.standardHermitianMetric` of $`V` is the constant real
two-form $`\omega(u, v) = \operatorname{Im} \langle u, v \rangle`; on $`\mathbb{C}^n` it is
$`\Sigma_j dx_j \land dy_j`. Its Hermitian form is the inner product
({forward}`TauCeti.twoFormHermitianForm_standardHermitianMetric`), and it is a Hermitian metric: it
is compatible with multiplication by $`i` ({forward}`TauCeti.compatible_standardHermitianMetric`).

Relative to it, the eigenvalue function of $`i \partial\partial\operatorname{bar}(\varphi)` is the
relative eigenvalue vector of $`2 L_{\varphi}(x)` for the inner product, and the complex Laplacian
is half the Euclidean Laplacian, $`\Delta_{\omega} \varphi = \Delta \varphi / 2`
({forward}`TauCeti.complexLaplacian_standardHermitianMetric`), where $`\Delta` is the Laplacian for
the real inner product $`\operatorname{Re} \langle \cdot, \cdot \rangle`; on $`\mathbb{C}^n` this is
$`\Delta_{\omega} \varphi = (1/2)\cdot\Sigma_j \left(\frac{\partial^2 \varphi}{\partial x_j^2} + \frac{\partial^2 \varphi}{\partial y_j^2}\right)`.

## Main definitions

* {forward}`TauCeti.standardHermitianMetric` of $`V`: the constant two-form
  $`\omega(u, v) = \operatorname{Im} \langle u, v \rangle`.

## Main results

* {forward}`TauCeti.twoFormHermitianForm_standardHermitianMetric`:
  $`H_{\omega} = \langle \cdot, \cdot \rangle`.
* {forward}`TauCeti.compatible_standardHermitianMetric`: $`\omega` is a Hermitian metric.
* {forward}`TauCeti.relEigenvalueFunction_standardHermitianMetric`:
  $`\lambda_{\omega}[i \partial\partial\operatorname{bar}(\varphi)](x)` is the relative eigenvalue
  vector of $`2 L_{\varphi}(x)` for the inner product.
* {forward}`TauCeti.complexLaplacian_standardHermitianMetric_eq_sum`:
  $`\Delta_{\omega} \varphi = 2\cdot\Sigma_j \operatorname{Re} L_{\varphi}(b_j, b_j)` for any
  orthonormal basis $`b`.
* {forward}`TauCeti.complexLaplacian_standardHermitianMetric`:
  $`\Delta_{\omega} \varphi = \Delta \varphi / 2` for $`\varphi` of class $`C^2`.
-/

public section

open Complex Module
open scoped ContDiff Manifold InnerProductSpace Laplacian

noncomputable section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable (V) in
/-- The *standard Hermitian metric* $`\omega(u, v) = \operatorname{Im} \langle u, v \rangle` of a
complex inner product space {lean}`V`, as a constant smooth two-form on {lean}`V`: the symplectic
form {lean}`TauCeti.imInnerSymplecticForm V`, made constant by {name}`SymplecticForm.constSmooth`.
On $`\mathbb{C}^n` it is $`\Sigma_j dx_j \land dy_j`, so that $`\omega(1, i) = 1` on $`\mathbb{C}`.
Its Hermitian form is the inner product. -/
def standardHermitianMetric : SmoothTwoForm 𝓘(ℝ, V) V :=
  (imInnerSymplecticForm V).constSmooth

variable (V) in
/-- The standard Hermitian metric is the symplectic form {lean}`TauCeti.imInnerSymplecticForm V`
made constant, so the {name}`SymplecticForm.constSmooth` API (closedness, nondegeneracy) applies to
it. -/
theorem standardHermitianMetric_eq_constSmooth :
    standardHermitianMetric V = (imInnerSymplecticForm V).constSmooth := (rfl)

/-- The standard Hermitian metric evaluates as
$`\omega(u, v) = \operatorname{Im} \langle u, v \rangle`. -/
@[simp]
theorem standardHermitianMetric_apply (x u v : V) :
    (standardHermitianMetric V).val x ![u, v] = (⟪u, v⟫_ℂ).im :=
  ((SmoothBundleForm.eval₂_apply _ x u v).symm.trans
    ((imInnerSymplecticForm V).constSmooth_apply x u v)).trans (imInnerSymplecticForm_apply u v)

/-- *The Hermitian form of the standard metric is the inner product*:
$`H_{\omega}(u, v) = \omega(u, i v) + i\cdot\omega(u, v) = \langle u, v \rangle`. -/
@[simp]
theorem twoFormHermitianForm_standardHermitianMetric (x u v : V) :
    twoFormHermitianForm V (standardHermitianMetric V).val x u v = ⟪u, v⟫_ℂ := by
  rw [twoFormHermitianForm_def, standardHermitianMetric_apply, standardHermitianMetric_apply]
  apply Complex.ext <;> simp [inner_smul_right]

/-- *The standard metric is a Hermitian metric*: it is invariant under, and tames,
multiplication by $`i`. -/
theorem compatible_standardHermitianMetric :
    (standardHermitianMetric V).Compatible
      (SmoothAlmostComplexStructure.ofComplexManifold V V) := by
  rw [SmoothAlmostComplexStructure.ofComplexManifold_self_eq_constSmooth,
    standardHermitianMetric_eq_constSmooth]
  exact SymplecticForm.compatible_constSmooth_iff.2 imInnerSymplecticForm_compatible

variable {φ : V → ℝ} {x : V}

/-- *The eigenvalue function of $`i \partial\partial\operatorname{bar}(\varphi)` relative to the
standard metric* is the relative eigenvalue vector of $`2 L_{\varphi}(x)` for the inner product. -/
theorem relEigenvalueFunction_standardHermitianMetric (h : ((2 : ℂ) • leviForm φ x).IsSymm) :
    relEigenvalueFunction V (standardHermitianMetric V) 0 φ x = h.relEigenvalues rfl := by
  refine compatible_standardHermitianMetric.relEigenvalueFunction_eq_of_isRelEigenvalueVector
    (fun _ _ ↦ by simp) ?_ (h.relEigenvalues_antitone rfl)
  have hD : ddbarHermitianForm V 0 φ x = fun u v ↦ ((2 : ℂ) • leviForm φ x) u v := by
    ext u v
    simp [manifoldLeviForm_eq_leviForm]
  rw [funext₂ (twoFormHermitianForm_standardHermitianMetric x), hD]
  exact h.isRelEigenvalueVector_relEigenvalues

section Laplacian

/-- *The complex Laplacian of the standard metric in an orthonormal basis*: for {lean}`φ` of class
$`C^2` at {lean}`x` and any orthonormal basis {lean}`b`,
$`\Delta_{\omega} \varphi(x) = 2\cdot\Sigma_j \operatorname{Re} L_{\varphi}(x)(b_j, b_j)`. -/
theorem complexLaplacian_standardHermitianMetric_eq_sum (hφ : ContDiffAt ℝ 2 φ x)
    (b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V) :
    complexLaplacian V (standardHermitianMetric V) φ x =
      2 * ∑ j, (leviForm φ x (b j) (b j)).re := by
  rw [compatible_standardHermitianMetric.complexLaplacian_eq_two_mul_sum
    (contMDiffAt_iff_contDiffAt.2 hφ) b fun i j ↦ by
      rw [twoFormHermitianForm_standardHermitianMetric, b.inner_eq_ite]]
  simp only [manifoldLeviForm_eq_leviForm]

attribute [local instance] InnerProductSpace.complexToReal

/-- *The complex Laplacian of the standard metric is half the Laplacian*: for {lean}`φ` of class
$`C^2` at {lean}`x`, $`\Delta_{\omega} \varphi(x) = \Delta \varphi(x) / 2`, where $`\Delta` is the
Laplacian for the real inner product $`\operatorname{Re} \langle \cdot, \cdot \rangle`. On
$`\mathbb{C}^n` this is
$`\Delta_{\omega} \varphi = (1/2)\cdot\Sigma_j \left(\frac{\partial^2 \varphi}{\partial x_j^2} + \frac{\partial^2 \varphi}{\partial y_j^2}\right)`.
-/
theorem complexLaplacian_standardHermitianMetric (hφ : ContDiffAt ℝ 2 φ x) :
    complexLaplacian V (standardHermitianMetric V) φ x = Δ φ x / 2 := by
  rw [complexLaplacian_standardHermitianMetric_eq_sum hφ (stdOrthonormalBasis ℂ V),
    sum_re_leviForm_apply_self (stdOrthonormalBasis ℂ V)]
  ring

end Laplacian

end TauCeti
