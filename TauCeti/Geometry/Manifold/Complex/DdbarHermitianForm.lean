/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.Vector
public import TauCeti.Analysis.Complex.QuadraticLeviForm
public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.Complex.TwoFormHermitianForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hermitian form of $`\alpha + i \partial\partial\operatorname{bar}(\varphi)` on a complex
manifold

Let $`X` be a complex manifold modelled on $`\mathcal{I}(\mathbb{C}, E)`, so that every tangent
space is $`E` and multiplication by $`i` is its almost complex structure $`J`. For a real two-form
$`\alpha` on the underlying real manifold, $`H_{\alpha}(x)` is the Hermitian
form $`H_{\alpha}(u, v) = \alpha(u, J v) + i\cdot\alpha(u, v)` of $`\alpha` at $`x`
({module}`TauCeti.Geometry.Manifold.Complex.TwoFormHermitianForm`). For a Hermitian metric
$`\omega`, a smooth two-form compatible with $`J`, it is the Hermitian inner product $`h` of
$`\omega`.

For a real function $`\varphi`, the real (1,1)-form $`i \partial\partial\operatorname{bar}(\varphi)`
has Hermitian form $`2\cdot L_{\varphi}`, where $`L_{\varphi}` is the Levi form $`L_{\varphi}(x)`;
with this normalization
$`i \partial\partial\operatorname{bar} |z|^2 = i \sum dz_j \wedge d\bar{z}_j` on $`\mathbb{C}^n`. So
$`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}(x)`, defined as
$`H_{\alpha}(x) + 2\cdot L_{\varphi}(x)`, is the Hermitian form of
$`\alpha + i \partial\partial\operatorname{bar}(\varphi)` at $`x`. The eigenvalues of this form
relative to $`h` ({name}`TauCeti.IsRelEigenvalueVector`) are the eigenvalues
$`\lambda_{\omega}[\alpha + i \partial\partial\operatorname{bar}(\varphi)]` that a complex Hessian
equation prescribes a symmetric function of.

## Main definitions

* $`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}(x)`: the Hermitian form
  $`H_{\alpha} + 2\cdot L_{\varphi}` of $`\alpha + i \partial\partial\operatorname{bar}(\varphi)`.
* {forward}`TauCeti.ddbarSesqForm`: the same form as a sesquilinear form, when $`\alpha` has type
  (1,1) at $`x`.

## Main results

* {forward}`TauCeti.ddbarHermitianForm_sub_twoFormHermitianForm`,
  {forward}`TauCeti.ddbarHermitianForm_const`, {forward}`TauCeti.ddbarHermitianForm_add`:
  $`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)} - H_{\alpha} = 2\cdot L_{\varphi}`,
  which vanishes for constant $`\varphi` and is additive in $`\varphi`.
* {forward}`TauCeti.isSymm_ddbarSesqForm`: if $`\alpha` has type (1,1) at $`x` and $`\varphi` is
  $`C^2` at $`x`, the form $`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}(x)` is a
  Hermitian sesquilinear form ({forward}`TauCeti.ddbarSesqForm`).
* {forward}`TauCeti.ddbarHermitianForm_add_form`:
  $`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}` is additive in $`\alpha`.
* {forward}`TauCeti.twoFormHermitianForm_add_ddbarForm`: where $`\varphi` is $`C^2`,
  $`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}` is the Hermitian form of the real
  two-form $`\alpha + i \partial\partial\operatorname{bar}(\varphi)` ({name}`TauCeti.ddbarForm`).
* {forward}`TauCeti.SmoothTwoForm.Compatible.exists_isRelEigenvalueVector_ddbarHermitianForm`:
  relative to a Hermitian metric, $`\alpha + i \partial\partial\operatorname{bar}(\varphi)` has a
  decreasingly sorted eigenvalue vector at $`x`, unique by
  {name}`TauCeti.IsRelEigenvalueVector.eq_of_antitone`.
* {forward}`TauCeti.SmoothTwoForm.Compatible.isRelEigenvalueVector_self_iff`:
  $`\lambda_{\omega}[\omega] = e`.
* {forward}`TauCeti.ddbarHermitianForm_zero_form_norm_sq`: on a complex inner product space,
  $`H_{i \partial\partial\operatorname{bar} |z|^2} = 2\cdot h`.
* {forward}`TauCeti.re_ddbarHermitianForm_zero_form_apply_self_nonpos_of_isLocalMax`: at a local
  maximum of a $`C^2` function $`\varphi`, the form
  $`H_{i \partial\partial\operatorname{bar}(\varphi)}` is negative semidefinite.

## References

* G. Székelyhidi, _Fully non-linear elliptic equations on compact Hermitian manifolds_,
  J. Differential Geom. 109 (2018), Section 2.
* B. Guo, D. H. Phong and F. Tong, _On L∞ estimates for complex Monge–Ampère equations_,
  Ann. of Math. 198 (2023), Section 2.
-/

public section

open Complex Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

section Forms

variable {α : RoughForm 𝓘(ℝ, E) X ℝ 2} {φ ψ : X → ℝ} {x : X}

variable (E) in
/-- The Hermitian form
$`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)} = H_{\alpha} + 2\cdot L_{\varphi}` of
the real (1,1)-form $`\alpha + i \partial\partial\operatorname{bar}(\varphi)` at {lean}`x`, where
$`L_{\varphi}` is the Levi form of {lean}`φ` ({name}`TauCeti.manifoldLeviForm`). -/
def ddbarHermitianForm (α : RoughForm 𝓘(ℝ, E) X ℝ 2) (φ : X → ℝ) (x : X) (u v : E) : ℂ :=
  twoFormHermitianForm E α x u v + 2 * manifoldLeviForm E φ x u v

/-- Unfolding lemma for {name}`ddbarHermitianForm`. -/
theorem ddbarHermitianForm_def (u v : E) :
    ddbarHermitianForm E α φ x u v =
      twoFormHermitianForm E α x u v + 2 * manifoldLeviForm E φ x u v :=
  (rfl)

/-- $`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)} - H_{\alpha} = 2\cdot L_{\varphi}`.
-/
theorem ddbarHermitianForm_sub_twoFormHermitianForm (u v : E) :
    ddbarHermitianForm E α φ x u v - twoFormHermitianForm E α x u v =
      2 * manifoldLeviForm E φ x u v := by
  rw [ddbarHermitianForm_def, add_sub_cancel_left]

/-- For a constant function $`\varphi`,
$`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)} = H_{\alpha}`. -/
@[simp]
theorem ddbarHermitianForm_const (c : ℝ) :
    ddbarHermitianForm E α (fun _ ↦ c) x = twoFormHermitianForm E α x := by
  ext u v
  simp [ddbarHermitianForm_def]

/-- For $`\varphi = 0`, $`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)} = H_{\alpha}`.
-/
@[simp]
theorem ddbarHermitianForm_zero : ddbarHermitianForm E α 0 x = twoFormHermitianForm E α x :=
  ddbarHermitianForm_const 0

/-- The form $`H_{(\alpha + \beta) + i \partial\partial\operatorname{bar}(\varphi)}` equals
$`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)} + H_{\beta}`.
-/
theorem ddbarHermitianForm_add_form (β : RoughForm 𝓘(ℝ, E) X ℝ 2) (u v : E) :
    ddbarHermitianForm E (α + β) φ x u v =
      ddbarHermitianForm E α φ x u v + twoFormHermitianForm E β x u v := by
  rw [ddbarHermitianForm_def, ddbarHermitianForm_def, twoFormHermitianForm_add]
  ring

/-- *The sum rule*:
$`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi + \psi)} = H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)} + 2\cdot L_{\psi}`
at a point where {lean}`φ` and {lean}`ψ` are $`C^2`. -/
theorem ddbarHermitianForm_add (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x)
    (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ x) (u v : E) :
    ddbarHermitianForm E α (φ + ψ) x u v =
      ddbarHermitianForm E α φ x u v + 2 * manifoldLeviForm E ψ x u v := by
  simp only [ddbarHermitianForm_def, manifoldLeviForm_add hφ hψ, LinearMap.add_apply]
  ring

/-- *$`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}` is the Hermitian form of
$`\alpha + i \partial\partial\operatorname{bar}(\varphi)`.* Where {lean}`φ` is $`C^2`, the form
$`H_{\alpha} + 2\cdot L_{\varphi}` is the Hermitian form of the real two-form
$`\alpha + i \partial\partial\operatorname{bar}(\varphi)`, built from {name}`TauCeti.ddbarForm`. -/
theorem twoFormHermitianForm_add_ddbarForm (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) (u v : E) :
    twoFormHermitianForm E (α + ddbarForm E φ) x u v = ddbarHermitianForm E α φ x u v := by
  rw [twoFormHermitianForm_add, ddbarHermitianForm_def,
    twoFormHermitianForm_def (α := ddbarForm E φ),
    mk_ddbarForm_apply_eq_two_mul_manifoldLeviForm hφ]

/-- For the zero form, $`H_{i \partial\partial\operatorname{bar}(\varphi)} = 2\cdot L_{\varphi}`. -/
@[simp]
theorem ddbarHermitianForm_zero_form (u v : E) :
    ddbarHermitianForm E 0 φ x u v = 2 * manifoldLeviForm E φ x u v := by
  rw [ddbarHermitianForm_def, twoFormHermitianForm_zero, zero_add]

variable (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])

variable (E φ) in
/-- If $`\alpha(x)` has type (1,1), the form
$`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}(x)` as a sesquilinear form, conjugate
linear in the first slot. -/
def ddbarSesqForm : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
  twoFormSesqForm E α x hα + (2 : ℂ) • manifoldLeviForm E φ x

/-- The sesquilinear form {name}`ddbarSesqForm` evaluates as
$`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}`. -/
@[simp]
theorem ddbarSesqForm_apply (u v : E) :
    ddbarSesqForm E φ hα u v = ddbarHermitianForm E α φ x u v := by
  simp [ddbarSesqForm, ddbarHermitianForm_def]

/-- The function underlying {name}`ddbarSesqForm` is
$`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}`. -/
theorem coe_ddbarSesqForm :
    (fun u v ↦ ddbarSesqForm E φ hα u v) = ddbarHermitianForm E α φ x :=
  funext fun u ↦ funext fun v ↦ ddbarSesqForm_apply hα u v

/-- *$`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}(x)` is Hermitian* if $`\alpha(x)`
has type (1,1) and {lean}`φ` is $`C^2` at {lean}`x`. -/
theorem isSymm_ddbarSesqForm (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
    (ddbarSesqForm E φ hα).IsSymm := by
  rw [ddbarSesqForm, two_smul]
  exact (isSymm_twoFormSesqForm hα).add
    ((isSymm_manifoldLeviForm hφ).add (isSymm_manifoldLeviForm hφ))

/-- *The sign at a local maximum.* If {lean}`φ` is $`C^2` at a local maximum {lean}`x`, then
$`H_{i \partial\partial\operatorname{bar}(\varphi)}(x)` is negative semidefinite. -/
theorem re_ddbarHermitianForm_zero_form_apply_self_nonpos_of_isLocalMax
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) (hmax : IsLocalMax φ x) (v : E) :
    (ddbarHermitianForm E 0 φ x v v).re ≤ 0 := by
  have h := re_manifoldLeviForm_apply_self_nonpos_of_isLocalMax hφ hmax v
  rw [ddbarHermitianForm_zero_form, show ((2 : ℂ) * manifoldLeviForm E φ x v v).re =
    2 * (manifoldLeviForm E φ x v v).re by simp]
  linarith

end Forms

section NormSq

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- *The normalization of $`i \partial\partial\operatorname{bar}`.* On a complex inner product space
{lean}`V` with Hermitian inner product $`h = \langle \cdot, \cdot \rangle`,
$`H_{i \partial\partial\operatorname{bar} |z|^2} = 2\cdot h`, that is,
$`i \partial\partial\operatorname{bar} |z|^2 = i \sum dz_j \wedge d\bar{z}_j`.
-/
theorem ddbarHermitianForm_zero_form_norm_sq (x u v : V) :
    ddbarHermitianForm V (0 : RoughForm 𝓘(ℝ, V) V ℝ 2) (fun z ↦ ‖z‖ ^ 2) x u v =
      2 * inner ℂ u v := by
  rw [ddbarHermitianForm_zero_form, manifoldLeviForm_eq_leviForm, leviForm_norm_sq,
    innerₛₗ_apply_apply]

end NormSq

namespace SmoothTwoForm

variable [IsManifold 𝓘(ℂ, E) ∞ X] {κ : SmoothTwoForm 𝓘(ℝ, E) X}

variable (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
include hκ

/-- *Eigenvalues relative to a Hermitian metric.* If $`\alpha(x)` has type (1,1) and {lean}`φ` is
$`C^2` at {lean}`x`, then $`\alpha + i \partial\partial\operatorname{bar}(\varphi)` has a
decreasingly sorted eigenvalue vector at {lean}`x` relative to the Hermitian metric {lean}`κ`; it is
unique by {name}`IsRelEigenvalueVector.eq_of_antitone`. -/
theorem Compatible.exists_isRelEigenvalueVector_ddbarHermitianForm
    {α : RoughForm 𝓘(ℝ, E) X ℝ 2} {φ : X → ℝ} {x : X}
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
    ∃ μ, Antitone μ ∧
      IsRelEigenvalueVector (twoFormHermitianForm E κ.val x) (ddbarHermitianForm E α φ x) μ := by
  rw [← coe_twoFormSesqForm (hκ.invariant.apply_I_smul_I_smul x), ← coe_ddbarSesqForm hα]
  exact exists_isRelEigenvalueVector (hκ.invariant.isSymm_twoFormSesqForm x)
    (fun _ ↦ hκ.re_twoFormSesqForm_apply_self_pos x) (isSymm_ddbarSesqForm hα hφ)

/-- *$`\lambda_{\kappa}[\kappa] = e`.* Relative to itself, a Hermitian metric has the eigenvalue
vector $`e = (1, \ldots, 1)`, and no other. -/
theorem Compatible.isRelEigenvalueVector_self_iff (x : X)
    {μ : Fin (finrank ℂ E) → ℝ} :
    IsRelEigenvalueVector (twoFormHermitianForm E κ.val x) (twoFormHermitianForm E κ.val x) μ ↔
      μ = 1 := by
  rw [← coe_twoFormSesqForm (hκ.invariant.apply_I_smul_I_smul x)]
  exact TauCeti.isRelEigenvalueVector_self_iff (hκ.invariant.isSymm_twoFormSesqForm x)
    fun _ ↦ hκ.re_twoFormSesqForm_apply_self_pos x

end SmoothTwoForm

end TauCeti
