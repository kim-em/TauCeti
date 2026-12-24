/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Hamiltonian
public import TauCeti.Geometry.Contact.Symplectization.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian vector fields on the symplectization

Let $`\alpha` be a contact form on a finite-dimensional manifold $`M`, and let
$`\mathbb{R} \times M` carry the symplectic form $`\omega = d(e^t \alpha)` of its symplectization
({name}`TauCeti.SmoothForm.symplectization`). We use the conventions $`\iota_{X_F} \omega = dF` and
$`\{F, G\} = \omega(X_F, X_G)` for symplectic Hamiltonian vector fields and Poisson brackets, and
$`\alpha(X_f) = f`, $`\iota_{X_f} d\alpha = (R_{\alpha} f) \alpha - df` for contact Hamiltonian
vector fields, where $`R_{\alpha}` is the Reeb vector field.

A function $`f` on $`M` determines the function $`e^t f` on $`\mathbb{R} \times M`, homogeneous of
degree one for the positive fibre coordinate $`r = e^t`. Its symplectic Hamiltonian vector field is

$`X_{e^t f} = (R_{\alpha} f) \partial_t - X_f`

({forward}`TauCeti.SmoothForm.IsContactForm.hamiltonianVectorField_symplectization_exp_mul`): it is
independent of $`t`, its component along $`M` is minus the contact Hamiltonian vector field of $`f`,
and its component along the real factor is the Reeb derivative of $`f`. In terms of $`r`, where
$`\partial_t = r \partial_r`, this reads $`X_{r f} = r (R_{\alpha} f) \partial_r - X_f`. For
$`f = 1` it gives $`X_{e^t} = -R_{\alpha}`
({forward}`TauCeti.SmoothForm.IsContactForm.hamiltonianVectorField_symplectization_exp`). The
equation $`\iota_Y \omega = d(e^t f)` for $`Y = (R_{\alpha} f) \partial_t - X` holds for any contact
Hamiltonian vector field $`X` of $`f` and any one-form $`\alpha`
({forward}`TauCeti.SmoothForm.IsContactHamiltonianVectorField.isHamiltonianVectorField_symplectization`);
the contact condition is only used to identify $`Y` with the Hamiltonian vector field.

Consequently the Poisson bracket of two homogeneous functions is again homogeneous:

$`\{e^t f, e^t g\} = e^t (d\alpha(X_f, X_g) + f R_{\alpha}(g) - g R_{\alpha}(f))`

({forward}`TauCeti.SmoothForm.IsContactForm.poissonBracket_symplectization_exp_mul`). The bracket on
the right is the Jacobi bracket of the contact form $`\alpha`; in terms of $`r` the identity reads
$`\{r f, r g\} = r \{f, g\}_{\alpha}`. In particular $`\{e^t, e^t g\} = e^t R_{\alpha}(g)`
({forward}`TauCeti.SmoothForm.IsContactForm.poissonBracket_symplectization_exp`).

## Main results

* {forward}`TauCeti.SmoothForm.IsContactHamiltonianVectorField.isHamiltonianVectorField_symplectization`:
  $`(R_{\alpha} f) \partial_t - X` is a Hamiltonian vector field of $`e^t f`.
* {forward}`TauCeti.SmoothForm.IsContactForm.hamiltonianVectorField_symplectization_exp_mul`:
  $`X_{e^t f} = (R_{\alpha} f) \partial_t - X_f`.
* {forward}`TauCeti.SmoothForm.IsContactForm.hamiltonianVectorField_symplectization_exp`:
  $`X_{e^t} = -R_{\alpha}`.
* {forward}`TauCeti.SmoothForm.IsContactForm.poissonBracket_symplectization_exp_mul`:
  $`\{e^t f, e^t g\} = e^t (d\alpha(X_f, X_g) + f R_{\alpha}(g) - g R_{\alpha}(f))`.

The formulas for $`X_{e^t f}` and $`\{e^t f, e^t g\}` hold at $`(t, x)` as soon as $`\alpha` is a
contact form at $`x`
({forward}`TauCeti.SmoothForm.hamiltonianVectorField_symplectization_exp_mul_of_isContactFormAt`,
{forward}`TauCeti.SmoothForm.poissonBracket_symplectization_exp_mul_of_isContactFormAt`), which is
what a local contact form of a contact structure provides.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Appendix 4 (contact structures, symplectization and contact
  Hamiltonians).
* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 2.3 (contact Hamiltonians).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1} {f g : M → ℝ} {X : (x : M) → TangentSpace I x}

/-- *Contraction of $`d(e^t \alpha)` with the lift of a tangent vector solving the contact
Hamiltonian equations at a point.* If a tangent vector {lean}`X` at $`x` satisfies
$`\alpha(X) = f(x)` and $`\iota_X d\alpha = (R_{\alpha} f) \alpha - df` at $`x`, and {lean}`f` is
differentiable at $`x`, then at $`(t, x)` the contraction of $`d(e^t \alpha)` with
$`(R_{\alpha} f)(x) \partial_t - X` is the differential of $`(t, x) \mapsto e^t f(x)`. -/
private theorem eval₂_mextDerivₗ_symplectization_of_apply_eq {p : ℝ × M}
    {X : TangentSpace I p.2} (hX : α.val p.2 ![X] = f p.2)
    (hdX : ∀ v, mextDeriv α.val p.2 ![X, v] =
      mvfderiv I f p.2 (α.reebVectorField p.2) * α.val p.2 ![v] - mvfderiv I f p.2 v)
    (hf : MDifferentiableAt I 𝓘(ℝ) f p.2) (w : TangentSpace (𝓘(ℝ).prod I) p) :
    SmoothBundleForm.eval₂ (mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization) p
        ((Manifold.tangentSpaceProdEquiv p).symm
          ((NormedSpace.fromTangentSpace p.1).symm (mvfderiv I f p.2 (α.reebVectorField p.2)),
            -X)) w =
      mvfderiv (𝓘(ℝ).prod I) (fun q : ℝ × M ↦ Real.exp q.1 * f q.2) p w := by
  have hexp (s : TangentSpace 𝓘(ℝ) p.1) :
      mvfderiv 𝓘(ℝ) Real.exp p.1 s = NormedSpace.fromTangentSpace p.1 s * Real.exp p.1 := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply, (Real.hasDerivAt_exp p.1).hasFDerivAt.fderiv]
    -- `ContinuousLinearMap.toSpanSingleton ℝ (eᵗ)` sends `s` to `s • eᵗ`, read through
    -- `NormedSpace.fromTangentSpace`.
    rfl
  rw [SmoothForm.eval₂_mextDerivₗ_symplectization,
    mvfderiv_comp_fst_mul_comp_snd_apply Real.differentiable_exp.differentiableAt.mdifferentiableAt
      hf,
    ContinuousLinearEquiv.apply_symm_apply, SmoothBundleForm.eval₂_neg_left,
    SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, hdX]
  simp only [ContinuousLinearEquiv.apply_symm_apply, apply_neg_vec, hX,
    Manifold.tangentSpaceProdEquiv_apply]
  linear_combination -f p.2 * hexp w.1

/-- *Contraction of $`d(e^t \alpha)` with the lift of a contact Hamiltonian vector field.* If
{lean}`X` is a contact Hamiltonian vector field of {lean}`f` for a one-form {lean}`α`, and {lean}`f`
is differentiable at $`x`, then at $`(t, x)` the contraction of $`d(e^t \alpha)` with
$`(R_{\alpha} f)(x) \partial_t - X(x)` is the differential of $`(t, x) \mapsto e^t f(x)`. -/
theorem IsContactHamiltonianVectorField.eval₂_mextDerivₗ_symplectization
    (hX : α.IsContactHamiltonianVectorField f X) {p : ℝ × M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f p.2) (w : TangentSpace (𝓘(ℝ).prod I) p) :
    SmoothBundleForm.eval₂ (mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization) p
        ((Manifold.tangentSpaceProdEquiv p).symm
          ((NormedSpace.fromTangentSpace p.1).symm (mvfderiv I f p.2 (α.reebVectorField p.2)),
            -X p.2)) w =
      mvfderiv (𝓘(ℝ).prod I) (fun q : ℝ × M ↦ Real.exp q.1 * f q.2) p w :=
  eval₂_mextDerivₗ_symplectization_of_apply_eq (hX.apply_eq p.2) (hX.mextDeriv_apply_eq p.2) hf w

/-- *Hamiltonian vector fields of homogeneous functions on the symplectization.* If {lean}`X` is a
contact Hamiltonian vector field of a differentiable function {lean}`f` for a one-form {lean}`α`,
then $`(t, x) \mapsto (R_{\alpha} f)(x) \partial_t - X(x)` is a Hamiltonian vector field of
$`(t, x) \mapsto e^t f(x)` for $`d(e^t \alpha)`. No contact condition on {lean}`α` is needed. -/
theorem IsContactHamiltonianVectorField.isHamiltonianVectorField_symplectization
    (hX : α.IsContactHamiltonianVectorField f X) (hf : MDifferentiable I 𝓘(ℝ) f) :
    SmoothTwoForm.IsHamiltonianVectorField (mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization)
      (fun p ↦ Real.exp p.1 * f p.2)
      (fun p ↦ (Manifold.tangentSpaceProdEquiv p).symm
        ((NormedSpace.fromTangentSpace p.1).symm (mvfderiv I f p.2 (α.reebVectorField p.2)),
          -X p.2)) :=
  SmoothTwoForm.isHamiltonianVectorField_iff.2 fun p ↦
    hX.eval₂_mextDerivₗ_symplectization (hf p.2)

section Pointwise

variable [FiniteDimensional ℝ E]

/-- *The Hamiltonian vector field of a homogeneous function on the symplectization, at a point.* If
{lean}`α` is a contact form at $`x` and {lean}`f` is differentiable at $`x`, the Hamiltonian vector
field of $`(t, x) \mapsto e^t f(x)` for $`d(e^t \alpha)` at $`(t, x)` is
$`(R_{\alpha} f) \partial_t - X_f`, where $`X_f` is the contact Hamiltonian vector field of
{lean}`f`. No contact condition is needed away from $`x`. -/
theorem hamiltonianVectorField_symplectization_exp_mul_of_isContactFormAt {p : ℝ × M}
    (hα : IsContactFormAt α.val p.2) (hf : MDifferentiableAt I 𝓘(ℝ) f p.2) :
    SmoothTwoForm.hamiltonianVectorField (mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization)
        (fun q ↦ Real.exp q.1 * f q.2) p =
      (Manifold.tangentSpaceProdEquiv p).symm
        ((NormedSpace.fromTangentSpace p.1).symm (mvfderiv I f p.2 (α.reebVectorField p.2)),
          -α.contactHamiltonianVectorField f p.2) := by
  have hinv := SmoothTwoForm.isInvertible_flat_iff.2
    ((nondegenerate_bilinFormAt_mextDerivₗ_symplectization_iff α p).2 hα)
  -- Both vectors have the same flat, the differential of `eᵗ f`, and the flat is injective.
  refine hinv.injective (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [SmoothTwoForm.flat_hamiltonianVectorField_of_isInvertible hinv, SmoothTwoForm.flat_apply,
    eval₂_mextDerivₗ_symplectization_of_apply_eq
      (apply_contactHamiltonianVectorField_of_isContactFormAt hα f)
      (mextDeriv_contactHamiltonianVectorField_left_of_isContactFormAt hα f) hf]

/-- *Poisson brackets of homogeneous functions on the symplectization, at a point.* If {lean}`α` is
a contact form at $`x` and {lean}`f` and {lean}`g` are differentiable at $`x`, the Poisson bracket
for $`d(e^t \alpha)` of $`(t, x) \mapsto e^t f(x)` and $`(t, x) \mapsto e^t g(x)` at $`(t, x)` is
$`e^t (d\alpha(X_f, X_g) + f R_{\alpha}(g) - g R_{\alpha}(f))`, where $`X_f`, $`X_g` are the contact
Hamiltonian vector fields. No contact condition is needed away from $`x`. -/
theorem poissonBracket_symplectization_exp_mul_of_isContactFormAt {p : ℝ × M}
    (hα : IsContactFormAt α.val p.2) (hf : MDifferentiableAt I 𝓘(ℝ) f p.2)
    (hg : MDifferentiableAt I 𝓘(ℝ) g p.2) :
    SmoothTwoForm.poissonBracket (mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization)
        (fun q ↦ Real.exp q.1 * f q.2) (fun q ↦ Real.exp q.1 * g q.2) p =
      Real.exp p.1 * (mextDeriv α.val p.2 ![α.contactHamiltonianVectorField f p.2,
          α.contactHamiltonianVectorField g p.2] +
        f p.2 * mvfderiv I g p.2 (α.reebVectorField p.2) -
        g p.2 * mvfderiv I f p.2 (α.reebVectorField p.2)) := by
  rw [SmoothTwoForm.poissonBracket_def,
    hamiltonianVectorField_symplectization_exp_mul_of_isContactFormAt hα hf,
    hamiltonianVectorField_symplectization_exp_mul_of_isContactFormAt hα hg,
    eval₂_mextDerivₗ_symplectization]
  simp only [ContinuousLinearEquiv.apply_symm_apply, apply_neg_vec,
    apply_contactHamiltonianVectorField_of_isContactFormAt hα, SmoothBundleForm.eval₂_neg_left,
    SmoothBundleForm.eval₂_neg_right, neg_neg]
  rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
  ring

end Pointwise

namespace IsContactForm

variable [FiniteDimensional ℝ E] (hα : α.IsContactForm)
include hα

/-- *The Hamiltonian vector field of a homogeneous function on the symplectization.* For a contact
form {lean}`α` and a function {lean}`f` differentiable at $`x`, the Hamiltonian vector field of
$`(t, x) \mapsto e^t f(x)` for $`d(e^t \alpha)` at $`(t, x)` is $`(R_{\alpha} f) \partial_t - X_f`,
where $`X_f` is the contact Hamiltonian vector field of {lean}`f`. With $`r = e^t`, this is
$`X_{r f} = r (R_{\alpha} f) \partial_r - X_f`. -/
theorem hamiltonianVectorField_symplectization_exp_mul {p : ℝ × M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f p.2) :
    SmoothTwoForm.hamiltonianVectorField (mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization)
        (fun q ↦ Real.exp q.1 * f q.2) p =
      (Manifold.tangentSpaceProdEquiv p).symm
        ((NormedSpace.fromTangentSpace p.1).symm (mvfderiv I f p.2 (α.reebVectorField p.2)),
          -α.contactHamiltonianVectorField f p.2) :=
  hamiltonianVectorField_symplectization_exp_mul_of_isContactFormAt
    (isContactForm_iff_forall_isContactFormAt.1 hα p.2) hf

/-- *The Hamiltonian vector field of the fibre coordinate.* For a contact form {lean}`α`, the
Hamiltonian vector field of $`(t, x) \mapsto e^t` for $`d(e^t \alpha)` is $`-R_{\alpha}`, minus the
Reeb vector field along {lean}`M`. -/
@[simp]
theorem hamiltonianVectorField_symplectization_exp (p : ℝ × M) :
    SmoothTwoForm.hamiltonianVectorField (mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization)
        (fun q ↦ Real.exp q.1) p =
      (Manifold.tangentSpaceProdEquiv p).symm (0, -α.reebVectorField p.2) := by
  have h := hα.hamiltonianVectorField_symplectization_exp_mul (f := fun _ ↦ 1) (p := p)
    mdifferentiableAt_const
  simp only [mul_one, mvfderiv_const, zero_apply, map_zero,
    hα.contactHamiltonianVectorField_const, Pi.smul_apply, one_smul] at h
  exact h

/-- *Poisson brackets of homogeneous functions on the symplectization.* For a contact form {lean}`α`
and functions {lean}`f` and {lean}`g` differentiable at $`x`, the Poisson bracket for
$`d(e^t \alpha)` of $`(t, x) \mapsto e^t f(x)` and $`(t, x) \mapsto e^t g(x)` is
$`e^t (d\alpha(X_f, X_g) + f R_{\alpha}(g) - g R_{\alpha}(f))`, where $`X_f`, $`X_g` are the contact
Hamiltonian vector fields. With $`r = e^t`, this is $`\{r f, r g\} = r \{f, g\}_{\alpha}` for the
Jacobi bracket $`\{f, g\}_{\alpha}` of {lean}`α`. -/
theorem poissonBracket_symplectization_exp_mul {p : ℝ × M} (hf : MDifferentiableAt I 𝓘(ℝ) f p.2)
    (hg : MDifferentiableAt I 𝓘(ℝ) g p.2) :
    SmoothTwoForm.poissonBracket (mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization)
        (fun q ↦ Real.exp q.1 * f q.2) (fun q ↦ Real.exp q.1 * g q.2) p =
      Real.exp p.1 * (mextDeriv α.val p.2 ![α.contactHamiltonianVectorField f p.2,
          α.contactHamiltonianVectorField g p.2] +
        f p.2 * mvfderiv I g p.2 (α.reebVectorField p.2) -
        g p.2 * mvfderiv I f p.2 (α.reebVectorField p.2)) :=
  poissonBracket_symplectization_exp_mul_of_isContactFormAt
    (isContactForm_iff_forall_isContactFormAt.1 hα p.2) hf hg

/-- *The Poisson bracket with the fibre coordinate.* For a contact form {lean}`α` and a function
{lean}`g` differentiable at $`x`, the Poisson bracket for $`d(e^t \alpha)` of $`(t, x) \mapsto e^t`
and $`(t, x) \mapsto e^t g(x)` is $`e^t R_{\alpha}(g)`. -/
theorem poissonBracket_symplectization_exp {p : ℝ × M} (hg : MDifferentiableAt I 𝓘(ℝ) g p.2) :
    SmoothTwoForm.poissonBracket (mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization)
        (fun q ↦ Real.exp q.1) (fun q ↦ Real.exp q.1 * g q.2) p =
      Real.exp p.1 * mvfderiv I g p.2 (α.reebVectorField p.2) := by
  have h := hα.poissonBracket_symplectization_exp_mul (f := fun _ ↦ 1) mdifferentiableAt_const hg
  simp only [mul_one, mvfderiv_const, zero_apply, mul_zero, sub_zero, one_mul,
    hα.contactHamiltonianVectorField_const, Pi.smul_apply, one_smul,
    hα.mextDeriv_reebVectorField_left, zero_add] at h
  exact h

end IsContactForm

end SmoothForm

end TauCeti
