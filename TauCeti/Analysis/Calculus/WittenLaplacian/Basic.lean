/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.SecondDerivative
import scripts.DocRoles

set_option doc.verso true

/-!
# The Witten Laplacian on Euclidean space and its frame formula

A differential form on $`\mathbb{R}^{\iota}` (for a finite linearly ordered type $`\iota`) is
written in the coordinates of the exterior basis $`dx^s = dx^{i_1} \land \cdots \land dx^{i_k}`,
$`s = \{i_1 < \cdots < i_k\}`, as a function
$`\varphi : (\iota \to \mathbb{R}) \to \operatorname{Finset}(\iota) \to \mathbb{R}`. On these forms
exterior multiplication by $`dx^i` and contraction with the coordinate vector field $`\partial_i`
are the coordinate operators $`\varepsilon_i`, given by {name}`Module.Basis.exteriorCreation` of the
standard basis {name}`Pi.basisFun` of $`\iota \to \mathbb{R}` at $`i` and
$`\iota_i = \operatorname{exteriorContraction}(i)`. The exterior derivative is
$`d = \sum_i \varepsilon_i \partial_i`, and for the Euclidean metric its formal adjoint is
$`d^* = -\sum_i \iota_i \partial_i`: $`\iota_i` is the transpose of $`\varepsilon_i`
({name}`Module.Basis.sum_exteriorCreation_apply_mul`) and $`-\partial_i` is the formal adjoint of
$`\partial_i`.

For a function $`f` and a real parameter $`t`, Witten's deformation $`d_t = e^{-tf} d e^{tf}` of the
exterior derivative is
$`d_t = d + t\, df \land = \sum_i \varepsilon_i (\partial_i + t\, \partial_i f)`
({forward}`TauCeti.euclideanWittenExtDeriv`), and its formal adjoint is
$`d_t^* = d^* + t\, \iota_{\nabla f} = \sum_i \iota_i (-\partial_i + t\, \partial_i f)`
({forward}`TauCeti.euclideanWittenCodifferential`), since multiplication by $`t\, \partial_i f` is
symmetric: the pointwise pairings $`\langle d_t \varphi, \psi\rangle` and
$`\langle \varphi, d_t^* \psi\rangle` differ by a divergence
({forward}`TauCeti.sum_euclideanWittenExtDeriv_mul_sub_sum_mul_euclideanWittenCodifferential`). The
*Witten Laplacian* is $`\Delta_t = d_t d_t^* + d_t^* d_t`
({forward}`TauCeti.euclideanWittenLaplacian`).

The main result is Witten's formula for $`\Delta_t` in the orthonormal frame $`\partial_i`
({forward}`TauCeti.euclideanWittenLaplacian_apply`): for a function $`f` and a form $`\varphi` that
are $`C^2` at the point,

$`\Delta_t \varphi = \Delta \varphi + t^2 |df|^2 \varphi + t \sum_{i,j} \operatorname{Hess} f(\partial_i, \partial_j) [\varepsilon_i, \iota_j] \varphi`,

where $`\Delta = -\sum_i \partial_i^2` is the Hodge Laplacian, acting coefficientwise, and
$`[\varepsilon_i, \iota_j] = \varepsilon_i \iota_j - \iota_j \varepsilon_i`. The zeroth-order term
$`t^2 |df|^2` is a potential that, at each point where $`df \ne 0`, grows like $`t^2` as
$`t \to \infty`, while at each point the Hessian term is an endomorphism of the finite-dimensional
fiber {forward_lean}`Finset ι → ℝ`, of size linear in $`t`. Under suitable global hypotheses, for
instance finitely many critical points, all nondegenerate, $`|df|` bounded below outside a compact
set and the Hessian of $`f` bounded, this is the mechanism by which the low-lying spectrum of
$`\Delta_t` concentrates near the critical points; no spectral statement is proved here. The proof
expands $`d_t d_t^*` and $`d_t^* d_t` and uses the canonical anticommutation relation
$`\varepsilon_i \iota_j + \iota_j \varepsilon_i = \delta_{ij}`
({name}`Module.Basis.exteriorCreation_mul_exteriorContraction_add_swap`), together with the symmetry
of second derivatives of $`C^2` maps.

## Main definitions

* {forward}`TauCeti.euclideanWittenExtDeriv`: the deformed exterior derivative
  $`d_t = d + t df \land`.
* {forward}`TauCeti.euclideanWittenCodifferential`: its formal adjoint
  $`d_t^* = d^* + t\, \iota_{\nabla f}`.
* {forward}`TauCeti.euclideanWittenLaplacian`: the Witten Laplacian $`d_t d_t^* + d_t^* d_t`.

## Main results

* {forward}`TauCeti.euclideanWittenExtDeriv_apply_eq_exp_smul`: the conjugation formula
  $`d_t = e^{-tf} d e^{tf}`, and its coordinate form
  {forward}`TauCeti.exp_mul_euclideanWittenExtDeriv_apply`: the $`dx^s`-coefficient of
  $`e^{tf} d_t \varphi` is
  $`\sum_{i \in s} \varepsilon(i, s)\, \partial_i (e^{tf} \varphi)_{s \setminus \{i\}}`.
* {forward}`TauCeti.euclideanWittenExtDeriv_euclideanWittenExtDeriv_apply`: $`d_t d_t = 0` on $`C^2`
  forms.
* {forward}`Filter.EventuallyEq.euclideanWittenLaplacian`: the Witten Laplacian is a local operator.
* {forward}`TauCeti.euclideanWittenLaplacian_comp_add_right`,
  {forward}`TauCeti.euclideanWittenLaplacian_const_add`: it commutes with translations and does not
  see constants added to $`f`.
* {forward}`TauCeti.sum_euclideanWittenExtDeriv_mul_sub_sum_mul_euclideanWittenCodifferential`: the
  Lagrange identity exhibiting $`d_t^*` as the formal adjoint of $`d_t`.
* {forward}`TauCeti.euclideanWittenLaplacian_apply`: Witten's frame formula for the Witten
  Laplacian.
* {forward}`TauCeti.sum_euclideanWittenLaplacian_apply_mul`: the frame formula paired pointwise with
  the form itself.
* {forward}`TauCeti.continuousAt_euclideanWittenLaplacian` and
  {forward}`TauCeti.continuous_euclideanWittenLaplacian`: the Witten Laplacian of a $`C^2` form is
  continuous.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations *10* (1985), 245–340, §2.
-/

public section

noncomputable section

namespace TauCeti

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- *The Witten differential* $`d_t = d + t df \land` on differential forms on
$`\mathbb{R}^{\iota}`, written in the coordinates of the exterior basis:
$`d_t \varphi = \sum_i \varepsilon_i (\partial_i \varphi + t\, \partial_i f \cdot \varphi)`, with
$`\varepsilon_i` exterior multiplication by $`dx^i`. -/
def euclideanWittenExtDeriv (f : (ι → ℝ) → ℝ) (t : ℝ) (φ : (ι → ℝ) → Finset ι → ℝ) :
    (ι → ℝ) → Finset ι → ℝ :=
  fun x ↦ ∑ i, (Pi.basisFun ℝ ι).exteriorCreation i
    (fderiv ℝ φ x (Pi.single i 1) + (t * fderiv ℝ f x (Pi.single i 1)) • φ x)

/-- *The Witten codifferential* $`d_t^* = d^* + t\, \iota_{\nabla f}`, the formal adjoint of the
Witten differential for the Euclidean metric, written in the coordinates of the exterior basis:
$`d_t^* \varphi = \sum_i \iota_i (-\partial_i \varphi + t\, \partial_i f \cdot \varphi)`, with
$`\iota_i` contraction with $`\partial_i`. -/
def euclideanWittenCodifferential (f : (ι → ℝ) → ℝ) (t : ℝ) (φ : (ι → ℝ) → Finset ι → ℝ) :
    (ι → ℝ) → Finset ι → ℝ :=
  fun x ↦ ∑ i, (Pi.basisFun ℝ ι).exteriorContraction i
    (-fderiv ℝ φ x (Pi.single i 1) + (t * fderiv ℝ f x (Pi.single i 1)) • φ x)

/-- *The Witten Laplacian* $`\Delta_t = d_t d_t^* + d_t^* d_t` on differential forms on
$`\mathbb{R}^{\iota}`. -/
def euclideanWittenLaplacian (f : (ι → ℝ) → ℝ) (t : ℝ) (φ : (ι → ℝ) → Finset ι → ℝ) :
    (ι → ℝ) → Finset ι → ℝ :=
  euclideanWittenExtDeriv f t (euclideanWittenCodifferential f t φ) +
    euclideanWittenCodifferential f t (euclideanWittenExtDeriv f t φ)

theorem euclideanWittenExtDeriv_apply (f : (ι → ℝ) → ℝ) (t : ℝ) (φ : (ι → ℝ) → Finset ι → ℝ)
    (x : ι → ℝ) :
    euclideanWittenExtDeriv f t φ x = ∑ i, (Pi.basisFun ℝ ι).exteriorCreation i
      (fderiv ℝ φ x (Pi.single i 1) + (t * fderiv ℝ f x (Pi.single i 1)) • φ x) :=
  (rfl)

theorem euclideanWittenCodifferential_apply (f : (ι → ℝ) → ℝ) (t : ℝ) (φ : (ι → ℝ) → Finset ι → ℝ)
    (x : ι → ℝ) :
    euclideanWittenCodifferential f t φ x = ∑ i, (Pi.basisFun ℝ ι).exteriorContraction i
      (-fderiv ℝ φ x (Pi.single i 1) + (t * fderiv ℝ f x (Pi.single i 1)) • φ x) :=
  (rfl)

theorem euclideanWittenLaplacian_def (f : (ι → ℝ) → ℝ) (t : ℝ) (φ : (ι → ℝ) → Finset ι → ℝ) :
    euclideanWittenLaplacian f t φ =
      euclideanWittenExtDeriv f t (euclideanWittenCodifferential f t φ) +
        euclideanWittenCodifferential f t (euclideanWittenExtDeriv f t φ) :=
  (rfl)

/-- At $`t = 0` the Witten differential is the exterior derivative
$`d = \sum_i \varepsilon_i \partial_i`. -/
theorem euclideanWittenExtDeriv_zero_apply (f : (ι → ℝ) → ℝ) (φ : (ι → ℝ) → Finset ι → ℝ)
    (x : ι → ℝ) :
    euclideanWittenExtDeriv f 0 φ x =
      ∑ i, (Pi.basisFun ℝ ι).exteriorCreation i (fderiv ℝ φ x (Pi.single i 1)) := by
  simp only [euclideanWittenExtDeriv_apply, zero_mul, zero_smul, add_zero]

/-- At $`t = 0` the Witten codifferential is the Euclidean codifferential
$`d^* = -\sum_i \iota_i \partial_i`. -/
theorem euclideanWittenCodifferential_zero_apply (f : (ι → ℝ) → ℝ) (φ : (ι → ℝ) → Finset ι → ℝ)
    (x : ι → ℝ) :
    euclideanWittenCodifferential f 0 φ x =
      -∑ i, (Pi.basisFun ℝ ι).exteriorContraction i (fderiv ℝ φ x (Pi.single i 1)) := by
  simp only [euclideanWittenCodifferential_apply, zero_mul, zero_smul, add_zero, map_neg,
    Finset.sum_neg_distrib]

/-- The Witten differential of the zero form is zero. -/
@[simp]
theorem euclideanWittenExtDeriv_zero_right (f : (ι → ℝ) → ℝ) (t : ℝ) :
    euclideanWittenExtDeriv f t (0 : (ι → ℝ) → Finset ι → ℝ) = 0 := by
  funext x
  simp [euclideanWittenExtDeriv_apply]

/-- The Witten codifferential of the zero form is zero. -/
@[simp]
theorem euclideanWittenCodifferential_zero_right (f : (ι → ℝ) → ℝ) (t : ℝ) :
    euclideanWittenCodifferential f t (0 : (ι → ℝ) → Finset ι → ℝ) = 0 := by
  funext x
  simp [euclideanWittenCodifferential_apply]

theorem euclideanWittenExtDeriv_add_apply (f : (ι → ℝ) → ℝ) (t : ℝ) {φ ψ : (ι → ℝ) → Finset ι → ℝ}
    {x : ι → ℝ} (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    euclideanWittenExtDeriv f t (φ + ψ) x =
      euclideanWittenExtDeriv f t φ x + euclideanWittenExtDeriv f t ψ x := by
  simp only [euclideanWittenExtDeriv_apply, fderiv_add hφ hψ, ← Finset.sum_add_distrib, ← map_add,
    add_apply, Pi.add_apply, smul_add]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  abel

theorem euclideanWittenCodifferential_add_apply (f : (ι → ℝ) → ℝ) (t : ℝ)
    {φ ψ : (ι → ℝ) → Finset ι → ℝ} {x : ι → ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hψ : DifferentiableAt ℝ ψ x) :
    euclideanWittenCodifferential f t (φ + ψ) x =
      euclideanWittenCodifferential f t φ x + euclideanWittenCodifferential f t ψ x := by
  simp only [euclideanWittenCodifferential_apply, fderiv_add hφ hψ, ← Finset.sum_add_distrib,
    ← map_add, add_apply, Pi.add_apply, smul_add, neg_add]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  abel

theorem euclideanWittenExtDeriv_const_smul (f : (ι → ℝ) → ℝ) (t c : ℝ)
    (φ : (ι → ℝ) → Finset ι → ℝ) :
    euclideanWittenExtDeriv f t (c • φ) = c • euclideanWittenExtDeriv f t φ := by
  funext x
  simp only [euclideanWittenExtDeriv_apply, fderiv_const_smul_field, Pi.smul_apply, Finset.smul_sum,
    ← map_smul, smul_apply, smul_add, smul_comm c]

theorem euclideanWittenCodifferential_const_smul (f : (ι → ℝ) → ℝ) (t c : ℝ)
    (φ : (ι → ℝ) → Finset ι → ℝ) :
    euclideanWittenCodifferential f t (c • φ) = c • euclideanWittenCodifferential f t φ := by
  funext x
  simp only [euclideanWittenCodifferential_apply, fderiv_const_smul_field, Pi.smul_apply,
    Finset.smul_sum, ← map_smul, smul_apply, smul_add, smul_neg, smul_comm c]

theorem euclideanWittenLaplacian_const_smul (f : (ι → ℝ) → ℝ) (t c : ℝ)
    (φ : (ι → ℝ) → Finset ι → ℝ) :
    euclideanWittenLaplacian f t (c • φ) = c • euclideanWittenLaplacian f t φ := by
  simp only [euclideanWittenLaplacian_def, euclideanWittenCodifferential_const_smul,
    euclideanWittenExtDeriv_const_smul, smul_add]

/-! ### Locality and translation -/

section Locality

open Topology

/-- The Witten differential near {lean}`x` depends only on {lean}`f` and {lean}`φ` near {lean}`x`.
-/
theorem _root_.Filter.EventuallyEq.euclideanWittenExtDeriv {f g : (ι → ℝ) → ℝ}
    {φ ψ : (ι → ℝ) → Finset ι → ℝ} {x : ι → ℝ} (hf : f =ᶠ[𝓝 x] g) (hφ : φ =ᶠ[𝓝 x] ψ) (t : ℝ) :
    euclideanWittenExtDeriv f t φ =ᶠ[𝓝 x] euclideanWittenExtDeriv g t ψ := by
  filter_upwards [hf.eventuallyEq_nhds, hφ.eventuallyEq_nhds, hφ] with y hfy hφy hy
  simp only [euclideanWittenExtDeriv_apply, hfy.fderiv_eq, hφy.fderiv_eq, hy]

/-- The Witten codifferential near {lean}`x` depends only on {lean}`f` and {lean}`φ` near {lean}`x`.
-/
theorem _root_.Filter.EventuallyEq.euclideanWittenCodifferential {f g : (ι → ℝ) → ℝ}
    {φ ψ : (ι → ℝ) → Finset ι → ℝ} {x : ι → ℝ} (hf : f =ᶠ[𝓝 x] g) (hφ : φ =ᶠ[𝓝 x] ψ) (t : ℝ) :
    euclideanWittenCodifferential f t φ =ᶠ[𝓝 x] euclideanWittenCodifferential g t ψ := by
  filter_upwards [hf.eventuallyEq_nhds, hφ.eventuallyEq_nhds, hφ] with y hfy hφy hy
  simp only [euclideanWittenCodifferential_apply, hfy.fderiv_eq, hφy.fderiv_eq, hy]

/-- *The Witten Laplacian is a local operator.* Near {lean}`x` it depends only on {lean}`f` and
{lean}`φ` near {lean}`x`. -/
theorem _root_.Filter.EventuallyEq.euclideanWittenLaplacian {f g : (ι → ℝ) → ℝ}
    {φ ψ : (ι → ℝ) → Finset ι → ℝ} {x : ι → ℝ} (hf : f =ᶠ[𝓝 x] g) (hφ : φ =ᶠ[𝓝 x] ψ) (t : ℝ) :
    euclideanWittenLaplacian f t φ =ᶠ[𝓝 x] euclideanWittenLaplacian g t ψ := by
  filter_upwards [hf.euclideanWittenExtDeriv (hf.euclideanWittenCodifferential hφ t) t,
    hf.euclideanWittenCodifferential (hf.euclideanWittenExtDeriv hφ t) t] with y h₁ h₂
  simp only [euclideanWittenLaplacian_def, Pi.add_apply, h₁, h₂]

/-- The Witten differential commutes with translations. -/
theorem euclideanWittenExtDeriv_comp_add_right (f : (ι → ℝ) → ℝ) (t : ℝ)
    (φ : (ι → ℝ) → Finset ι → ℝ) (p : ι → ℝ) :
    euclideanWittenExtDeriv (fun x ↦ f (x + p)) t (fun x ↦ φ (x + p)) =
      fun x ↦ euclideanWittenExtDeriv f t φ (x + p) := by
  funext x
  simp only [euclideanWittenExtDeriv_apply, fderiv_comp_add_right]

/-- The Witten codifferential commutes with translations. -/
theorem euclideanWittenCodifferential_comp_add_right (f : (ι → ℝ) → ℝ) (t : ℝ)
    (φ : (ι → ℝ) → Finset ι → ℝ) (p : ι → ℝ) :
    euclideanWittenCodifferential (fun x ↦ f (x + p)) t (fun x ↦ φ (x + p)) =
      fun x ↦ euclideanWittenCodifferential f t φ (x + p) := by
  funext x
  simp only [euclideanWittenCodifferential_apply, fderiv_comp_add_right]

/-- The Witten Laplacian commutes with translations: translating both {lean}`f` and {lean}`φ` by
{lean}`p` translates $`\Delta_t \varphi` by {lean}`p`. -/
theorem euclideanWittenLaplacian_comp_add_right (f : (ι → ℝ) → ℝ) (t : ℝ)
    (φ : (ι → ℝ) → Finset ι → ℝ) (p : ι → ℝ) :
    euclideanWittenLaplacian (fun x ↦ f (x + p)) t (fun x ↦ φ (x + p)) =
      fun x ↦ euclideanWittenLaplacian f t φ (x + p) := by
  funext x
  simp only [euclideanWittenLaplacian_def, Pi.add_apply, euclideanWittenExtDeriv_comp_add_right,
    euclideanWittenCodifferential_comp_add_right]

/-- Adding a constant to {lean}`f` does not change the Witten differential. -/
@[simp]
theorem euclideanWittenExtDeriv_const_add (b : ℝ) (f : (ι → ℝ) → ℝ) (t : ℝ) :
    euclideanWittenExtDeriv (fun x ↦ b + f x) t = euclideanWittenExtDeriv f t := by
  funext φ x
  simp only [euclideanWittenExtDeriv_apply, fderiv_const_add]

/-- Adding a constant to {lean}`f` does not change the Witten codifferential. -/
@[simp]
theorem euclideanWittenCodifferential_const_add (b : ℝ) (f : (ι → ℝ) → ℝ) (t : ℝ) :
    euclideanWittenCodifferential (fun x ↦ b + f x) t = euclideanWittenCodifferential f t := by
  funext φ x
  simp only [euclideanWittenCodifferential_apply, fderiv_const_add]

/-- Adding a constant to {lean}`f` does not change the Witten Laplacian. -/
@[simp]
theorem euclideanWittenLaplacian_const_add (b : ℝ) (f : (ι → ℝ) → ℝ) (t : ℝ) :
    euclideanWittenLaplacian (fun x ↦ b + f x) t = euclideanWittenLaplacian f t := by
  funext φ
  simp only [euclideanWittenLaplacian_def, euclideanWittenExtDeriv_const_add,
    euclideanWittenCodifferential_const_add]

end Locality

/-- *The Witten differential is the conjugate $`d_t = e^{-tf} d e^{tf}` of the exterior derivative.*
For {lean}`f` and {lean}`φ` differentiable at {lean}`x`, $`d_t \varphi = e^{-tf} d (e^{tf} \varphi)`
at {lean}`x`. -/
theorem euclideanWittenExtDeriv_apply_eq_exp_smul {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ}
    {x : ι → ℝ} (hf : DifferentiableAt ℝ f x) (hφ : DifferentiableAt ℝ φ x) (t : ℝ) :
    euclideanWittenExtDeriv f t φ x =
      Real.exp (-(t * f x)) • euclideanWittenExtDeriv f 0 (fun y ↦ Real.exp (t * f y) • φ y) x := by
  have h := ((hf.hasFDerivAt.const_mul t).exp).fun_smul hφ.hasFDerivAt
  rw [euclideanWittenExtDeriv_zero_apply, h.fderiv, euclideanWittenExtDeriv_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_smul]
  congr 1
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_add, smul_smul, smul_eq_mul, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, one_smul]

/-- The weighted Witten differential is exact: $`e^{tf} d_t \varphi = d (e^{tf} \varphi)`, so the
$`dx^s`-coefficient of $`e^{tf} d_t \varphi` is the signed sum over $`i \in s` of the partial
derivatives $`\partial_i` of the $`dx^{s \setminus \{i\}}`-coefficients of $`e^{tf} \varphi`. -/
theorem exp_mul_euclideanWittenExtDeriv_apply {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ}
    {x : ι → ℝ} (hf : DifferentiableAt ℝ f x) (hφ : DifferentiableAt ℝ φ x) (t : ℝ)
    (s : Finset ι) :
    Real.exp (t * f x) * euclideanWittenExtDeriv f t φ x s =
      ∑ i ∈ s, ((ExteriorAlgebra.basisEraseSign i s : ℤ) : ℝ) *
        fderiv ℝ (fun y ↦ Real.exp (t * f y) * φ y (s.erase i)) x (Pi.single i 1) := by
  set G : (ι → ℝ) → Finset ι → ℝ := fun y ↦ Real.exp (t * f y) • φ y
  have hG : DifferentiableAt ℝ G x := ((hf.const_mul t).exp).smul hφ
  rw [euclideanWittenExtDeriv_apply_eq_exp_smul hf hφ]
  simp only [euclideanWittenExtDeriv_zero_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, Finset.sum_apply]
  rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by
    simp [Module.Basis.exteriorCreation_apply, hi]]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h := fderiv_apply hG (s.erase i)
  simp only [G, Pi.smul_apply, smul_eq_mul] at h
  simp only [Module.Basis.exteriorCreation_apply, hi, ↓reduceIte, Units.smul_def, zsmul_eq_mul, h,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- *The Lagrange identity: $`d_t^*` is the formal adjoint of $`d_t`.* For forms {lean}`φ`,
{lean}`ψ` differentiable at {lean}`x`, the pointwise pairings $`\langle d_t \varphi, \psi\rangle`
and $`\langle \varphi, d_t^* \psi\rangle` differ by the divergence
$`\sum_i \partial_i \langle \varphi, \iota_i \psi\rangle`, whose integral vanishes for compactly
supported forms. -/
theorem sum_euclideanWittenExtDeriv_mul_sub_sum_mul_euclideanWittenCodifferential
    (f : (ι → ℝ) → ℝ) (t : ℝ) {φ ψ : (ι → ℝ) → Finset ι → ℝ} {x : ι → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    ∑ s, euclideanWittenExtDeriv f t φ x s * ψ x s -
        ∑ s, φ x s * euclideanWittenCodifferential f t ψ x s =
      ∑ i, fderiv ℝ (fun y ↦ ∑ s, φ y s * (Pi.basisFun ℝ ι).exteriorContraction i (ψ y) s) x
        (Pi.single i 1) := by
  set ε := (Pi.basisFun ℝ ι).exteriorCreation
  set κ := (Pi.basisFun ℝ ι).exteriorContraction
  -- The derivative of the pairing `⟨φ, ιᵢ ψ⟩`, by the product rule.
  have hpair : ∀ i, fderiv ℝ (fun y ↦ ∑ s, φ y s * κ i (ψ y) s) x (Pi.single i 1) =
      ∑ s, (fderiv ℝ φ x (Pi.single i 1) s * κ i (ψ x) s +
        φ x s * κ i (fderiv ℝ ψ x (Pi.single i 1)) s) := by
    intro i
    have hφs : ∀ s, HasFDerivAt (fun y ↦ φ y s)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset ι ↦ ℝ) s).comp
          (fderiv ℝ φ x)) x := fun s ↦
      (hasFDerivAt_apply (𝕜 := ℝ) s (φ x)).comp x hφ.hasFDerivAt
    have hψs : ∀ s, HasFDerivAt (fun y ↦ κ i (ψ y) s)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset ι ↦ ℝ) s).comp
          ((LinearMap.toContinuousLinearMap (κ i)).comp (fderiv ℝ ψ x))) x := fun s ↦ by
      have := (hasFDerivAt_apply (𝕜 := ℝ) s (LinearMap.toContinuousLinearMap (κ i) (ψ x))).comp x
        ((LinearMap.toContinuousLinearMap (κ i)).hasFDerivAt.comp x hψ.hasFDerivAt)
      simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap'] using this
    have h : HasFDerivAt (fun y ↦ ∑ s, φ y s * κ i (ψ y) s)
        (∑ s, (φ x s • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset ι ↦ ℝ) s).comp
          ((LinearMap.toContinuousLinearMap (κ i)).comp (fderiv ℝ ψ x)) +
          κ i (ψ x) s • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset ι ↦ ℝ) s).comp
            (fderiv ℝ φ x))) x :=
      HasFDerivAt.fun_sum fun s _ ↦ (hφs s).mul (hψs s)
    rw [h.fderiv]
    simp [add_comm, mul_comm]
  have e₁ : ∑ s, euclideanWittenExtDeriv f t φ x s * ψ x s = ∑ i, ∑ s, ε i
      (fderiv ℝ φ x (Pi.single i 1) + (t * fderiv ℝ f x (Pi.single i 1)) • φ x) s * ψ x s := by
    simp only [euclideanWittenExtDeriv_apply, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have e₂ : ∑ s, φ x s * euclideanWittenCodifferential f t ψ x s = ∑ i, ∑ s, φ x s * κ i
      (-fderiv ℝ ψ x (Pi.single i 1) + (t * fderiv ℝ f x (Pi.single i 1)) • ψ x) s := by
    simp only [euclideanWittenCodifferential_apply, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [e₁, e₂, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(Pi.basisFun ℝ ι).sum_exteriorCreation_apply_mul, ← Finset.sum_sub_distrib, hpair]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [map_add, map_neg, map_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

section FrameFormula

/-- The derivative of a sum $`\sum_i L_i (c\, \partial_i \varphi + t\, \partial_i f \cdot \varphi)`
of summands of a Witten operator, for fixed linear maps $`L_i` of the coefficient space. -/
private theorem fderiv_sum_wittenSummand_apply {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ}
    {x : ι → ℝ} (hf : ContDiffAt ℝ 2 f x) (hφ : ContDiffAt ℝ 2 φ x) (t c : ℝ)
    (L : ι → Module.End ℝ (Finset ι → ℝ)) (w : ι → ℝ) :
    fderiv ℝ (fun y ↦ ∑ i, L i (c • fderiv ℝ φ y (Pi.single i 1) +
        (t * fderiv ℝ f y (Pi.single i 1)) • φ y)) x w =
      ∑ i, L i (c • fderiv ℝ (fderiv ℝ φ) x w (Pi.single i 1) +
        (t * fderiv ℝ (fderiv ℝ f) x w (Pi.single i 1)) • φ x +
          (t * fderiv ℝ f x (Pi.single i 1)) • fderiv ℝ φ x w) := by
  simpa only [LinearMap.coe_toContinuousLinearMap'] using
    fderiv_sum_comp_smul_fderiv_add_mul_fderiv_smul_apply
      (fun i ↦ LinearMap.toContinuousLinearMap (L i)) (fun i ↦ Pi.single i 1) hf hφ t c w

/-- *The Witten differential squares to zero*: $`d_t d_t \varphi = 0` at {lean}`x` for {lean}`f` and
{lean}`φ` that are $`C^2` at {lean}`x`. -/
theorem euclideanWittenExtDeriv_euclideanWittenExtDeriv_apply {f : (ι → ℝ) → ℝ}
    {φ : (ι → ℝ) → Finset ι → ℝ} {x : ι → ℝ} (hf : ContDiffAt ℝ 2 f x) (hφ : ContDiffAt ℝ 2 φ x)
    (t : ℝ) : euclideanWittenExtDeriv f t (euclideanWittenExtDeriv f t φ) x = 0 := by
  set ε := (Pi.basisFun ℝ ι).exteriorCreation
  set D : ι → Finset ι → ℝ := fun i ↦ fderiv ℝ φ x (Pi.single i 1)
  set S : ι → ι → Finset ι → ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single j 1)
  set g : ι → ℝ := fun i ↦ fderiv ℝ f x (Pi.single i 1)
  set H : ι → ι → ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)
  have hS : ∀ i j, S i j = S j i := fun i j ↦ (hφ.isSymmSndFDerivAt (by simp)) _ _
  have hH : ∀ i j, H i j = H j i := fun i j ↦ (hf.isSymmSndFDerivAt (by simp)) _ _
  set X : ι → ι → Finset ι → ℝ := fun j i ↦
    S j i + (t * H j i) • φ x + (t * g i) • D j + (t * g j) • D i + (t ^ 2 * g j * g i) • φ x
  have hdiff : euclideanWittenExtDeriv f t φ = fun y ↦ ∑ i, ε i ((1 : ℝ) •
      fderiv ℝ φ y (Pi.single i 1) + (t * fderiv ℝ f y (Pi.single i 1)) • φ y) := by
    funext y
    simp only [euclideanWittenExtDeriv_apply, one_smul, ε]
  rw [euclideanWittenExtDeriv_apply,
    ← (Pi.basisFun ℝ ι).sum_sum_exteriorCreation_exteriorCreation_eq_zero X
      fun i j ↦ by simp only [X, hS i j, hH i j]; module]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hdiff, fderiv_sum_wittenSummand_apply hf hφ t 1 ε (Pi.single j 1), ← hdiff,
    euclideanWittenExtDeriv_apply, Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ε, X, D, S, g, H, map_add, map_smul]
  module

/-- *Witten's frame formula.* For a function {lean}`f` and a form {lean}`φ` on $`\mathbb{R}^{\iota}`
that are $`C^2` at {lean}`x`, the Witten Laplacian at {lean}`x` is

$`\Delta_t \varphi = -\sum_i \partial_i^2 \varphi + t^2 |df|^2 \varphi + t \sum_{i,j} \operatorname{Hess} f(\partial_i, \partial_j) [\varepsilon_i, \iota_j] \varphi`,

with $`[\varepsilon_i, \iota_j] = \varepsilon_i \iota_j - \iota_j \varepsilon_i` the commutator of
exterior multiplication by $`dx^i` and contraction with $`\partial_j`. -/
theorem euclideanWittenLaplacian_apply {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ}
    {x : ι → ℝ} (hf : ContDiffAt ℝ 2 f x) (hφ : ContDiffAt ℝ 2 φ x) (t : ℝ) :
    euclideanWittenLaplacian f t φ x =
      ∑ i, (-fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single i 1) +
          (t ^ 2 * fderiv ℝ f x (Pi.single i 1) ^ 2) • φ x) +
        t • ∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) •
          ⁅(Pi.basisFun ℝ ι).exteriorCreation i, (Pi.basisFun ℝ ι).exteriorContraction j⁆
            (φ x) := by
  set ε := (Pi.basisFun ℝ ι).exteriorCreation
  set κ := (Pi.basisFun ℝ ι).exteriorContraction
  -- Abbreviations for the first and second derivatives at `x`.
  set D : ι → Finset ι → ℝ := fun i ↦ fderiv ℝ φ x (Pi.single i 1)
  set S : ι → ι → Finset ι → ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single j 1)
  set g : ι → ℝ := fun i ↦ fderiv ℝ f x (Pi.single i 1)
  set H : ι → ι → ℝ := fun i j ↦ fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)
  have hS : ∀ i j, S i j = S j i := fun i j ↦ (hφ.isSymmSndFDerivAt (by simp)) _ _
  have hH : ∀ i j, H i j = H j i := fun i j ↦ (hf.isSymmSndFDerivAt (by simp)) _ _
  -- The two halves of the Laplacian as double sums of creation-contraction products.
  set Z : ι → ι → Finset ι → ℝ := fun i j ↦
    -S i j + (t * g j) • D i - (t * g i) • D j + (t ^ 2 * g i * g j) • φ x
  set W : ι → ι → Finset ι → ℝ := fun i j ↦ (t * H i j) • φ x
  have hcod : euclideanWittenCodifferential f t φ = fun y ↦ ∑ i, κ i ((-1 : ℝ) •
      fderiv ℝ φ y (Pi.single i 1) + (t * fderiv ℝ f y (Pi.single i 1)) • φ y) := by
    funext y
    simp only [euclideanWittenCodifferential_apply, neg_one_smul, κ]
  have hdiff : euclideanWittenExtDeriv f t φ = fun y ↦ ∑ i, ε i ((1 : ℝ) •
      fderiv ℝ φ y (Pi.single i 1) + (t * fderiv ℝ f y (Pi.single i 1)) • φ y) := by
    funext y
    simp only [euclideanWittenExtDeriv_apply, one_smul, ε]
  have h₁ : euclideanWittenExtDeriv f t (euclideanWittenCodifferential f t φ) x =
      ∑ i, ∑ j, ε i (κ j (Z i j + W i j)) := by
    rw [euclideanWittenExtDeriv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcod, fderiv_sum_wittenSummand_apply hf hφ t (-1) κ (Pi.single i 1), ← hcod,
      euclideanWittenCodifferential_apply, Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ε, κ, Z, W, D, S, g, H, map_add, map_sub, map_smul, map_neg]
    module
  have h₂ : euclideanWittenCodifferential f t (euclideanWittenExtDeriv f t φ) x =
      ∑ i, ∑ j, κ j (ε i (Z i j - W i j)) := by
    rw [euclideanWittenCodifferential_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdiff, fderiv_sum_wittenSummand_apply hf hφ t 1 ε (Pi.single j 1), ← hdiff,
      euclideanWittenExtDeriv_apply, Finset.smul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hS' := hS j i
    have hH' := hH j i
    simp only [S, H] at hS' hH'
    simp only [ε, κ, Z, W, D, S, g, H, hS', hH', map_add, map_sub, map_smul, map_neg]
    module
  rw [euclideanWittenLaplacian_def, Pi.add_apply, h₁, h₂,
    sum_creation_contraction_of_anticommutator ε κ
      (Pi.basisFun ℝ ι).exteriorCreation_mul_exteriorContraction_add_swap,
    Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Z]
    module
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [W, H, map_smul, smul_smul]

/-- Witten's frame formula paired pointwise with the form itself: for {lean}`f` and {lean}`φ` that
are $`C^2` at {lean}`x`,
$`\langle \Delta_t \varphi, \varphi\rangle = \sum_i \langle -\partial_i^2 \varphi, \varphi\rangle + t^2 |df|^2 |\varphi|^2 + t \langle \sum_{i,j} \partial_i \partial_j f\, [\varepsilon_i, \iota_j] \varphi, \varphi\rangle`
at {lean}`x`, where $`\langle \psi, \varphi\rangle = \sum_s \psi(s) \varphi(s)`. -/
theorem sum_euclideanWittenLaplacian_apply_mul {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ}
    {x : ι → ℝ} (hf : ContDiffAt ℝ 2 f x) (hφ : ContDiffAt ℝ 2 φ x) (t : ℝ) :
    ∑ s, euclideanWittenLaplacian f t φ x s * φ x s =
      ∑ i, ∑ s, -fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single i 1) s * φ x s +
        t ^ 2 * ((∑ i, fderiv ℝ f x (Pi.single i 1) ^ 2) * ∑ s, φ x s ^ 2) +
        t * ∑ s, (∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) •
          ⁅(Pi.basisFun ℝ ι).exteriorCreation i, (Pi.basisFun ℝ ι).exteriorContraction j⁆
            (φ x)) s * φ x s := by
  rw [euclideanWittenLaplacian_apply hf hφ]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · congr 1
    · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- The Witten Laplacian is additive on forms that are $`C^2` at the point, for {lean}`f` that is
$`C^2` at the point. -/
theorem euclideanWittenLaplacian_add_apply {f : (ι → ℝ) → ℝ} {φ ψ : (ι → ℝ) → Finset ι → ℝ}
    {x : ι → ℝ} (hf : ContDiffAt ℝ 2 f x) (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ x)
    (t : ℝ) :
    euclideanWittenLaplacian f t (φ + ψ) x =
      euclideanWittenLaplacian f t φ x + euclideanWittenLaplacian f t ψ x := by
  have hd : fderiv ℝ (φ + ψ) =ᶠ[nhds x] fderiv ℝ φ + fderiv ℝ ψ := by
    filter_upwards [hφ.eventually (by simp), hψ.eventually (by simp)] with y hφy hψy
    exact fderiv_add (hφy.differentiableAt (by norm_num)) (hψy.differentiableAt (by norm_num))
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hψ' : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [euclideanWittenLaplacian_apply (φ := φ + ψ) hf (hφ.add hψ),
    euclideanWittenLaplacian_apply hf hφ, euclideanWittenLaplacian_apply hf hψ, hd.fderiv_eq,
    fderiv_add hφ' hψ']
  simp only [add_apply, Pi.add_apply, map_add, smul_add, neg_add, Finset.sum_add_distrib]
  abel

/-- The Witten Laplacian of a form that is $`C^2` at {lean}`x`, for a function {lean}`f` that is
$`C^2` at {lean}`x`, is continuous at {lean}`x`. -/
theorem continuousAt_euclideanWittenLaplacian {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ}
    {x : ι → ℝ} (hf : ContDiffAt ℝ 2 f x) (hφ : ContDiffAt ℝ 2 φ x) (t : ℝ) :
    ContinuousAt (euclideanWittenLaplacian f t φ) x := by
  have hφ₂ := hφ.continuousAt_fderiv_fderiv le_rfl
  have hf₁ := hf.continuousAt_fderiv two_ne_zero
  have hf₂ := hf.continuousAt_fderiv_fderiv le_rfl
  refine ContinuousAt.congr (f := fun y ↦
      ∑ i, (-fderiv ℝ (fderiv ℝ φ) y (Pi.single i 1) (Pi.single i 1) +
          (t ^ 2 * fderiv ℝ f y (Pi.single i 1) ^ 2) • φ y) +
        t • ∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) y (Pi.single i 1) (Pi.single j 1) •
          ⁅(Pi.basisFun ℝ ι).exteriorCreation i, (Pi.basisFun ℝ ι).exteriorContraction j⁆
            (φ y)) ?_ ?_
  · refine ContinuousAt.add (tendsto_finsetSum _ fun i _ ↦ ?_)
      (ContinuousAt.const_smul (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_) t)
    · exact ((hφ₂.clm_apply continuousAt_const).clm_apply continuousAt_const).neg.add
        ((continuousAt_const.mul ((hf₁.clm_apply continuousAt_const).pow 2)).smul
          hφ.continuousAt)
    · exact ((hf₂.clm_apply continuousAt_const).clm_apply continuousAt_const).smul
        ((LinearMap.continuous_of_finiteDimensional _).continuousAt.comp hφ.continuousAt)
  · filter_upwards [hf.eventually (by simp), hφ.eventually (by simp)] with y hfy hφy
    exact (euclideanWittenLaplacian_apply hfy hφy t).symm

/-- The Witten Laplacian of a $`C^2` form, for a $`C^2` function {lean}`f`, is continuous. -/
theorem continuous_euclideanWittenLaplacian {f : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hφ : ContDiff ℝ 2 φ) (t : ℝ) :
    Continuous (euclideanWittenLaplacian f t φ) :=
  continuous_iff_continuousAt.2 fun _ ↦
    continuousAt_euclideanWittenLaplacian hf.contDiffAt hφ.contDiffAt t

end FrameFormula

end TauCeti
