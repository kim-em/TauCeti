/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.Sorted
public import TauCeti.Geometry.Manifold.Complex.DdbarHermitianForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenvalue functions and the complex Laplacian on a Hermitian manifold

Let $`X` be a complex manifold modelled on $`\mathcal{I}(\mathbb{C}, E)` with a Hermitian metric
$`\kappa`, a smooth two-form compatible with multiplication by $`i`, whose Hermitian form at $`x` is
the inner product $`h_x` ({name}`TauCeti.twoFormHermitianForm`). For a real two-form $`\alpha` and a
real function $`\varphi`, the *eigenvalue function*
$`x \mapsto \lambda_{\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)](x)`
({forward}`TauCeti.relEigenvalueFunction`) is the decreasingly sorted eigenvalue vector of the
Hermitian form
$`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}(x) = H_{\alpha}(x) + 2\cdot L_{\varphi}(x)`
({name}`TauCeti.ddbarHermitianForm`) relative to $`h_x` ({name}`TauCeti.relEigenvalueVector`). With
$`\varphi = 0` it is $`\lambda_{\kappa}[\alpha]`, and with $`\alpha = 0` it is
$`\lambda_{\kappa}[i \partial\partial\operatorname{bar}(\varphi)]`. The *complex Laplacian* of
$`\varphi` ({forward}`TauCeti.complexLaplacian`) is
$`\Delta_{\kappa} \varphi = \Sigma_j \lambda_j[i \partial\partial\operatorname{bar}(\varphi)]`.

## Main definitions

* {forward}`TauCeti.relEigenvalueFunction`: given $`E`, $`\kappa`, $`\alpha`, $`\varphi` and a
  point $`x`, the eigenvalue vector
  $`\lambda_{\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)](x)`.
* {forward}`TauCeti.complexLaplacian`: given $`E`, $`\kappa`, $`\varphi` and a point $`x`, the
  complex Laplacian $`\Delta_{\kappa} \varphi(x)`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.Compatible.isRelEigenvalueVector_relEigenvalueFunction`: where
  $`\alpha` has type (1,1) and $`\varphi` is $`C^2`,
  $`\lambda_{\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)](x)` is an eigenvalue
  vector of $`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}(x)` relative to $`h_x`.
* {forward}`TauCeti.SmoothTwoForm.Compatible.relEigenvalueFunction_eq_of_isRelEigenvalueVector`: it
  is the only antitone one.
* {forward}`TauCeti.relEigenvalueFunction_add_ddbarForm`: where $`\varphi` is $`C^2`,
  $`\lambda_{\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)]` is the eigenvalue
  vector of the real two-form $`\alpha + i \partial\partial\operatorname{bar}(\varphi)` built from
  {name}`TauCeti.ddbarForm`.
* {forward}`TauCeti.SmoothTwoForm.Compatible.forall_relEigenvalueFunction_pos_iff`: the eigenvalues
  are all positive exactly when $`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}(x)` is
  positive definite.
* {forward}`TauCeti.SmoothTwoForm.Compatible.relEigenvalueFunction_self`:
  $`\lambda_{\kappa}[\kappa] = e`.
* {forward}`TauCeti.SmoothTwoForm.Compatible.relEigenvalueFunction_add_smul_self`:
  $`\lambda_{\kappa}[\alpha + t\cdot\kappa + i \partial\partial\operatorname{bar}(\varphi)] = \lambda_{\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)] + t\cdot e`.
* {forward}`TauCeti.SmoothTwoForm.Compatible.relEigenvalueFunction_smul_left`:
  $`\lambda_{s\cdot\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)] = s^{-1}\cdot\lambda_{\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)]`
  for $`s > 0`.
* {forward}`TauCeti.SmoothTwoForm.Compatible.sum_relEigenvalueFunction_eq_sum_re`:
  $`\Sigma_j \lambda_j[\alpha + i \partial\partial\operatorname{bar}(\varphi)] = \operatorname{tr}_h H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}`,
  the trace relative to $`h_x`.
* {forward}`TauCeti.complexLaplacian_const`: $`\Delta_{\kappa} c = 0` for a constant $`c`.
* {forward}`TauCeti.SmoothTwoForm.Compatible.complexLaplacian_eq_two_mul_sum`:
  $`\Delta_{\kappa} \varphi = 2\cdot tr_h L_{\varphi}`, that is
  $`\Delta_{\kappa} \varphi(x) = 2\cdot\Sigma_j \operatorname{Re} L_{\varphi}(x)(b_j, b_j)` for any
  $`h_x`-orthonormal basis $`b`.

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
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

variable (E) in
/-- The *eigenvalue function*
$`\lambda_{\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)](x)`: the decreasingly
sorted eigenvalue vector of the Hermitian form
$`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}(x)` relative to the Hermitian form
$`h_x` of {lean}`κ`. -/
def relEigenvalueFunction (κ : SmoothTwoForm 𝓘(ℝ, E) X) (α : RoughForm 𝓘(ℝ, E) X ℝ 2)
    (φ : X → ℝ) (x : X) : Fin (finrank ℂ E) → ℝ :=
  relEigenvalueVector (twoFormHermitianForm E κ.val x) (ddbarHermitianForm E α φ x)

variable (E) in
/-- The *complex Laplacian*
$`\Delta_{\kappa} \varphi(x) = \Sigma_j \lambda_j[i \partial\partial\operatorname{bar}(\varphi)](x)`
relative to the Hermitian metric {lean}`κ`. -/
def complexLaplacian (κ : SmoothTwoForm 𝓘(ℝ, E) X) (φ : X → ℝ) (x : X) : ℝ :=
  ∑ j, relEigenvalueFunction E κ 0 φ x j

/-- Unfolding lemma for {name}`relEigenvalueFunction`. -/
theorem relEigenvalueFunction_def (κ : SmoothTwoForm 𝓘(ℝ, E) X) (α : RoughForm 𝓘(ℝ, E) X ℝ 2)
    (φ : X → ℝ) (x : X) : relEigenvalueFunction E κ α φ x =
      relEigenvalueVector (twoFormHermitianForm E κ.val x) (ddbarHermitianForm E α φ x) :=
  (rfl)

/-- Unfolding lemma for {name}`complexLaplacian`. -/
theorem complexLaplacian_def (κ : SmoothTwoForm 𝓘(ℝ, E) X) (φ : X → ℝ) (x : X) :
    complexLaplacian E κ φ x = ∑ j, relEigenvalueFunction E κ 0 φ x j :=
  (rfl)

/-- The eigenvalue function is sorted decreasingly. -/
theorem antitone_relEigenvalueFunction (κ : SmoothTwoForm 𝓘(ℝ, E) X)
    (α : RoughForm 𝓘(ℝ, E) X ℝ 2) (φ : X → ℝ) (x : X) :
    Antitone (relEigenvalueFunction E κ α φ x) :=
  antitone_relEigenvalueVector _ _

/-- *The eigenvalue function of the form $`\alpha + i \partial\partial\operatorname{bar}(\varphi)`.*
Where {lean}`φ` is $`C^2`, the eigenvalues
$`\lambda_{\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)](x)` are those of the real
two-form $`\alpha + i \partial\partial\operatorname{bar}(\varphi)` ({name}`TauCeti.ddbarForm`). -/
theorem relEigenvalueFunction_add_ddbarForm (κ : SmoothTwoForm 𝓘(ℝ, E) X)
    (α : RoughForm 𝓘(ℝ, E) X ℝ 2) {φ : X → ℝ} {x : X} (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
    relEigenvalueFunction E κ (α + ddbarForm E φ) 0 x = relEigenvalueFunction E κ α φ x := by
  rw [relEigenvalueFunction_def, relEigenvalueFunction_def, ddbarHermitianForm_zero]
  congr 1
  ext u v
  exact twoFormHermitianForm_add_ddbarForm hφ u v

/-- *The complex Laplacian of a constant vanishes.* -/
@[simp]
theorem complexLaplacian_const (κ : SmoothTwoForm 𝓘(ℝ, E) X) (c : ℝ) (x : X) :
    complexLaplacian E κ (fun _ ↦ c) x = 0 := by
  have h0 : ddbarHermitianForm E 0 (fun _ ↦ c) x = fun _ _ ↦ 0 := by
    ext u v
    simp
  simp [complexLaplacian_def, relEigenvalueFunction_def, h0]

namespace SmoothTwoForm

variable {κ : SmoothTwoForm 𝓘(ℝ, E) X}
  {α : RoughForm 𝓘(ℝ, E) X ℝ 2} {φ : X → ℝ} {x : X}

variable (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
include hκ

/-- *The eigenvalue function is an eigenvalue vector.* Where {lean}`α` has type (1,1) and {lean}`φ`
is $`C^2`, $`\lambda_{\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)](x)` is an
eigenvalue vector of $`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}(x)` relative to
$`h_x`. -/
theorem Compatible.isRelEigenvalueVector_relEigenvalueFunction
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
    IsRelEigenvalueVector (twoFormHermitianForm E κ.val x) (ddbarHermitianForm E α φ x)
      (relEigenvalueFunction E κ α φ x) :=
  isRelEigenvalueVector_relEigenvalueVector_of_exists
    (hκ.exists_isRelEigenvalueVector_ddbarHermitianForm hα hφ)

/-- A (1,1)-form with nonnegative values on complex lines has nonnegative relative eigenvalues. -/
theorem Compatible.relEigenvalueFunction_zero_nonneg
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hpos : ∀ v : E, 0 ≤ α x ![v, I • v]) (i : Fin (finrank ℂ E)) :
    0 ≤ relEigenvalueFunction E κ α 0 x i := by
  obtain ⟨b, hb⟩ := (isRelEigenvalueVector_def _ _ _).mp
    (hκ.isRelEigenvalueVector_relEigenvalueFunction (φ := (0 : X → ℝ)) hα contMDiffAt_const)
  have hdiag := congrArg Complex.re (hb i i).2
  simp only [ddbarHermitianForm_zero, twoFormHermitianForm_def, ite_true] at hdiag
  -- The real part of the scalar embedded in `ℂ` is that scalar.
  change α x ![b i, I • b i] = relEigenvalueFunction E κ α 0 x i at hdiag
  exact hdiag ▸ hpos (b i)

/-- *Positive eigenvalues are positivity of the form.* Where {lean}`α` has type (1,1) and {lean}`φ`
is $`C^2`, the eigenvalues
$`\lambda_{\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)](x)` are all positive
exactly when the Hermitian form $`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}(x)` is
positive definite. -/
theorem Compatible.forall_relEigenvalueFunction_pos_iff [FiniteDimensional ℂ E]
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
    (∀ i, 0 < relEigenvalueFunction E κ α φ x i) ↔
      ∀ v : E, v ≠ 0 → 0 < (ddbarHermitianForm E α φ x v v).re := by
  have hμ := hκ.isRelEigenvalueVector_relEigenvalueFunction hα hφ
  rw [← coe_twoFormSesqForm (hκ.invariant.apply_I_smul_I_smul x), ← coe_ddbarSesqForm hα] at hμ
  simpa using hμ.forall_pos_iff

/-- *The eigenvalue function is the sorted eigenvalue vector.* Where {lean}`α` has type (1,1), an
antitone eigenvalue vector of $`H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}(x)`
relative to $`h_x` is
$`\lambda_{\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)](x)`. -/
theorem Compatible.relEigenvalueFunction_eq_of_isRelEigenvalueVector
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v]) {μ : Fin (finrank ℂ E) → ℝ}
    (hμ : IsRelEigenvalueVector (twoFormHermitianForm E κ.val x) (ddbarHermitianForm E α φ x) μ)
    (hμa : Antitone μ) : relEigenvalueFunction E κ α φ x = μ := by
  rw [relEigenvalueFunction_def]
  rw [← coe_twoFormSesqForm (hκ.invariant.apply_I_smul_I_smul x), ← coe_ddbarSesqForm hα]
    at hμ ⊢
  exact hμ.relEigenvalueVector_eq hμa

/-- *$`\lambda_{\kappa}[\kappa] = e`.* -/
theorem Compatible.relEigenvalueFunction_self (x : X) :
    relEigenvalueFunction E κ κ.val 0 x = 1 :=
  hκ.relEigenvalueFunction_eq_of_isRelEigenvalueVector (hκ.invariant.apply_I_smul_I_smul x)
    (by rw [ddbarHermitianForm_zero]; exact (hκ.isRelEigenvalueVector_self_iff x).2 rfl)
    antitone_const

/-- *Shifting by the metric shifts the eigenvalues*: where {lean}`α` has type (1,1) and {lean}`φ` is
$`C^2`,
$`\lambda_{\kappa}[\alpha + t\cdot\kappa + i \partial\partial\operatorname{bar}(\varphi)] = \lambda_{\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)] + t\cdot e`.
-/
theorem Compatible.relEigenvalueFunction_add_smul_self
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) (t : ℝ) :
    relEigenvalueFunction E κ (α + t • κ.val) φ x =
      relEigenvalueFunction E κ α φ x + fun _ ↦ t := by
  have hform : ddbarHermitianForm E (α + t • κ.val) φ x = fun u v ↦
      ddbarHermitianForm E α φ x u v + (t : ℂ) * twoFormHermitianForm E κ.val x u v := by
    ext u v
    simp [ddbarHermitianForm_add_form, twoFormHermitianForm_smul]
  refine hκ.relEigenvalueFunction_eq_of_isRelEigenvalueVector (fun u v ↦ ?_) ?_
    ((antitone_relEigenvalueFunction κ α φ x).add_const t)
  · simp [hα, hκ.invariant.apply_I_smul_I_smul x]
  · rw [hform]
    exact (hκ.isRelEigenvalueVector_relEigenvalueFunction hα hφ).add_smul_self t

/-- *Scaling the metric scales the eigenvalues inversely*: where {lean}`α` has type (1,1), for
$`s > 0`,
$`\lambda_{s\cdot\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)] = s^{-1}\cdot\lambda_{\kappa}[\alpha + i \partial\partial\operatorname{bar}(\varphi)]`.
-/
theorem Compatible.relEigenvalueFunction_smul_left
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v]) {s : ℝ} (hs : 0 < s) :
    relEigenvalueFunction E (s • κ) α φ x = s⁻¹ • relEigenvalueFunction E κ α φ x := by
  have hform : twoFormHermitianForm E (s • κ).val x = fun u v ↦
      ((s : ℂ) • twoFormSesqForm E κ.val x (hκ.invariant.apply_I_smul_I_smul x)) u v := by
    ext u v
    simp [twoFormHermitianForm_smul]
  rw [relEigenvalueFunction_def, relEigenvalueFunction_def, hform,
    ← coe_twoFormSesqForm (hκ.invariant.apply_I_smul_I_smul x), ← coe_ddbarSesqForm hα]
  exact relEigenvalueVector_smul_left hs

/-- *The sum of the eigenvalues is the trace*: where {lean}`α` has type (1,1) and {lean}`φ` is
$`C^2`,
$`\Sigma_j \lambda_j[\alpha + i \partial\partial\operatorname{bar}(\varphi)](x) = \Sigma_j \operatorname{Re} H_{\alpha + i \partial\partial\operatorname{bar}(\varphi)}(x)(b_j, b_j)`
for any family {lean}`b` orthonormal for $`h_x`. -/
theorem Compatible.sum_relEigenvalueFunction_eq_sum_re
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) (b : Fin (finrank ℂ E) → E)
    (hb : ∀ i j, twoFormHermitianForm E κ.val x (b i) (b j) = if i = j then 1 else 0) :
    ∑ j, relEigenvalueFunction E κ α φ x j = ∑ j, (ddbarHermitianForm E α φ x (b j) (b j)).re := by
  rw [relEigenvalueFunction_def, ← coe_twoFormSesqForm (hκ.invariant.apply_I_smul_I_smul x),
    ← coe_ddbarSesqForm hα]
  exact sum_relEigenvalueVector_eq_sum_re_apply (hκ.invariant.isSymm_twoFormSesqForm x)
    (fun _ ↦ hκ.re_twoFormSesqForm_apply_self_pos x) (isSymm_ddbarSesqForm hα hφ) b
    fun i j ↦ by rw [twoFormSesqForm_apply]; exact hb i j

/-- *The complex Laplacian is twice the trace of the Levi form*: if {lean}`φ` is $`C^2` at
{lean}`x`, then
$`\Delta_{\kappa} \varphi(x) = 2\cdot\Sigma_j \operatorname{Re} L_{\varphi}(x)(b_j, b_j)` for any
family {lean}`b` orthonormal for $`h_x`. -/
theorem Compatible.complexLaplacian_eq_two_mul_sum (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x)
    (b : Fin (finrank ℂ E) → E)
    (hb : ∀ i j, twoFormHermitianForm E κ.val x (b i) (b j) = if i = j then 1 else 0) :
    complexLaplacian E κ φ x = 2 * ∑ j, (manifoldLeviForm E φ x (b j) (b j)).re := by
  rw [complexLaplacian_def, hκ.sum_relEigenvalueFunction_eq_sum_re (fun _ _ ↦ by simp) hφ b hb,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ddbarHermitianForm_zero_form]
  simp

end SmoothTwoForm

end TauCeti
