/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Jacobi
public import TauCeti.Geometry.Contact.Standard
import TauCeti.Geometry.Contact.Rescale
import TauCeti.Geometry.Contact.Standard.Hamiltonian
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jacobi bracket of the standard contact form

On $`\mathbb{R}^3 = \mathbb{R} \times \mathbb{R} \times \mathbb{R}` with coordinates
$`p = (x, y, z)`, let $`\alpha = dz - x dy` be the standard contact form
({name}`TauCeti.standardContactForm`), with Reeb vector field $`R_{\alpha} = \partial_z` and contact
Hamiltonian vector fields
$`X_f = (x f_z + f_y) \partial_x - f_x \partial_y + (f - x f_x) \partial_z`
({name}`TauCeti.contactHamiltonianVectorField_standardContactForm`). This file computes its Jacobi
bracket $`\{f, g\}_{\alpha} = d\alpha(X_f, X_g) + f R_{\alpha}(g) - g R_{\alpha}(f)`
({name}`TauCeti.SmoothForm.jacobiBracket`) in coordinates. Writing $`f_x`, $`f_y`, $`f_z` for the
partial derivatives of $`f`,

$`\{f, g\}_{\alpha} = (x f_z + f_y) g_x - f_x g_y + (f - x f_x) g_z - g f_z`

({forward}`TauCeti.jacobiBracket_standardContactForm`), the derivative $`X_f(g)` of $`g` along
$`X_f` corrected by $`-g R_{\alpha}(f)`. As for the contact Hamiltonian vector fields, the formula
holds for all functions, with the Fréchet derivative of a function read as zero where it is not
differentiable.

For the coordinate functions it gives

$`\{x, y\}_{\alpha} = -1`,  $`\{y, z\}_{\alpha} = y`,  $`\{z, x\}_{\alpha} = 0`

({forward}`TauCeti.jacobiBracket_standardContactForm_x_y`,
{forward}`TauCeti.jacobiBracket_standardContactForm_y_z`,
{forward}`TauCeti.jacobiBracket_standardContactForm_z_x`). The bracket $`\{x, y\}_{\alpha}` is
entirely the term $`d\alpha(X_x, X_y) = -1`, since $`R_{\alpha} x = R_{\alpha} y = 0`. By
{name}`TauCeti.SmoothForm.IsContactForm.contactHamiltonianVectorField_jacobiBracket`, the Lie
bracket of $`X_x = -\partial_y` and $`X_y = \partial_x + y \partial_z` is therefore the contact
Hamiltonian vector field of the constant $`-1`, which is $`-R_{\alpha} = -\partial_z`
({forward}`TauCeti.mlieBracket_contactHamiltonianVectorField_standardContactForm_x_y`). This fixes
the sign of the $`d\alpha` term in the bracket: with $`-d\alpha(X_f, X_g)` in its place, $`\{x, y\}`
would be $`+1`, whose contact Hamiltonian vector field $`\partial_z` is not $`[X_x, X_y]`.

The three coordinate brackets are stated as equalities of functions, so they rewrite iterated
brackets of coordinates. For instance the three terms of the Jacobi identity
$`\{x, \{y, z\}\} + \{y, \{z, x\}\} + \{z, \{x, y\}\} = 0` become $`\{x, y\} = -1`, $`\{y, 0\} = 0`
and $`\{z, -1\} = R_{\alpha} z = 1`, the last two by
{name}`TauCeti.SmoothForm.IsContactForm.jacobiBracket_const_right`.

The same computations fix the transition law between trivializations of the contact line. For the
contact form $`\alpha' = 2\alpha`, which has the same kernel and coorientation, the field
$`X_x = -\partial_y` takes the value $`\alpha'(X_x) = 2x`
({forward}`TauCeti.two_smul_standardContactForm_apply_contactHamiltonianVectorField_x`), and it is
the $`\alpha'`-Hamiltonian field of $`2x`
({forward}`TauCeti.contactHamiltonianVectorField_two_smul_standardContactForm_two_mul_x`): the
section of the contact line represented by $`x` for $`\alpha` is represented by $`2x` for
$`\alpha'`. Accordingly $`\{2x, 2y\}_{\alpha'} = -2 = 2 \{x, y\}_{\alpha}`
({forward}`TauCeti.jacobiBracket_two_smul_standardContactForm_two_mul_x_two_mul_y`), an instance of
$`\{h f, h g\}_{h \alpha} = h \{f, g\}_{\alpha}`
({name}`TauCeti.SmoothForm.IsContactForm.jacobiBracket_of_eq_smul`). The rule $`f \mapsto f / h`
would represent the section by $`x / 2`, whose $`\alpha'`-Hamiltonian field is
$`-\frac{1}{4} \partial_y \ne X_x`
({forward}`TauCeti.contactHamiltonianVectorField_two_smul_standardContactForm_x_div_two`,
{forward}`TauCeti.contactHamiltonianVectorField_two_smul_standardContactForm_x_div_two_ne`).

## Main results

* {forward}`TauCeti.jacobiBracket_standardContactForm`: the Jacobi bracket of $`dz - x\,dy` in
  coordinates.
* {forward}`TauCeti.jacobiBracket_standardContactForm_x_y`,
  {forward}`TauCeti.jacobiBracket_standardContactForm_y_z`,
  {forward}`TauCeti.jacobiBracket_standardContactForm_z_x`: the brackets of the coordinate
  functions.
* {forward}`TauCeti.mlieBracket_contactHamiltonianVectorField_standardContactForm_x_y`:
  $`[X_x, X_y] = X_{-1} = -\partial_z`.
* {forward}`TauCeti.contactHamiltonianVectorField_two_smul_standardContactForm_two_mul_x`,
  {forward}`TauCeti.jacobiBracket_two_smul_standardContactForm_two_mul_x_two_mul_y`: for
  $`\alpha' = 2\alpha`, the $`\alpha'`-Hamiltonian field of $`2x` is $`X_x`, and
  $`\{2x, 2y\}_{\alpha'} = -2`.
* {forward}`TauCeti.contactHamiltonianVectorField_two_smul_standardContactForm_x_div_two_ne`: the
  $`\alpha'`-Hamiltonian field of $`x / 2` is not $`X_x`.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 2.3 (contact Hamiltonians and the Jacobi bracket).
-/

public section

noncomputable section

open VectorField
open scoped Manifold

namespace TauCeti

/-- *The Jacobi bracket of $`dz - x\,dy`.* For all functions {lean}`f` and {lean}`g` on
$`\mathbb{R}^3`, the Jacobi bracket for the standard contact form is
$`\{f, g\}_{\alpha} = (x f_z + f_y) g_x - f_x g_y + (f - x f_x) g_z - g f_z`, where
$`f_x = df(\partial_x)`, $`f_y = df(\partial_y)`, $`f_z = df(\partial_z)`, and similarly for
{lean}`g`. -/
theorem jacobiBracket_standardContactForm (f g : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    standardContactForm.jacobiBracket f g p =
      (p.1 * fderiv ℝ f p (0, 0, 1) + fderiv ℝ f p (0, 1, 0)) * fderiv ℝ g p (1, 0, 0) -
          fderiv ℝ f p (1, 0, 0) * fderiv ℝ g p (0, 1, 0) +
        (f p - p.1 * fderiv ℝ f p (1, 0, 0)) * fderiv ℝ g p (0, 0, 1) -
          g p * fderiv ℝ f p (0, 0, 1) := by
  -- `{f, g}_α = X_f(g) - g R_α(f)`, with `X_f(g)` expanded in the coordinates of `X_f`.
  rw [isContactForm_standardContactForm.jacobiBracket_eq_mvfderiv, mvfderiv_eq_fderiv_apply,
    mvfderiv_eq_fderiv_apply, reebVectorField_standardContactForm, standardReebField_apply,
    ← ContinuousLinearMap.coe_coe (fderiv ℝ g p), LinearMap.apply_eq_smul_add_smul_add_smul _
      (standardContactForm.contactHamiltonianVectorField f p),
    contactHamiltonianVectorField_standardContactForm]
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul]
  ring

/-- The Jacobi bracket of the coordinates $`x` and $`y` for $`dz - x\,dy` is
$`\{x, y\}_{\alpha} = -1`. -/
@[simp]
theorem jacobiBracket_standardContactForm_x_y :
    standardContactForm.jacobiBracket (fun q ↦ q.1) (fun q ↦ q.2.1) = fun _ ↦ -1 := by
  funext p
  rw [jacobiBracket_standardContactForm, fderiv_fst, hasFDerivAt_snd.fst.fderiv]
  simp

/-- The Jacobi bracket of the coordinates $`y` and $`z` for $`dz - x\,dy` is
$`\{y, z\}_{\alpha} = y`. -/
@[simp]
theorem jacobiBracket_standardContactForm_y_z :
    standardContactForm.jacobiBracket (fun q ↦ q.2.1) (fun q ↦ q.2.2) = fun q ↦ q.2.1 := by
  funext p
  rw [jacobiBracket_standardContactForm, hasFDerivAt_snd.fst.fderiv, hasFDerivAt_snd.snd.fderiv]
  simp

/-- The Jacobi bracket of the coordinates $`z` and $`x` for $`dz - x\,dy` is
$`\{z, x\}_{\alpha} = 0`. -/
@[simp]
theorem jacobiBracket_standardContactForm_z_x :
    standardContactForm.jacobiBracket (fun q ↦ q.2.2) (fun q ↦ q.1) = fun _ ↦ 0 := by
  funext p
  rw [jacobiBracket_standardContactForm, hasFDerivAt_snd.snd.fderiv, fderiv_fst]
  simp

/-- *The Lie bracket of $`X_x` and $`X_y`.* For $`dz - x\,dy`, the Lie bracket of the contact
Hamiltonian vector fields $`X_x = -\partial_y` and $`X_y = \partial_x + y \partial_z` is minus the
Reeb vector field, $`[X_x, X_y] = -\partial_z`. This is the contact Hamiltonian vector field
$`X_{-1} = -R_{\alpha}` of the constant $`-1 = \{x, y\}_{\alpha}`. -/
theorem mlieBracket_contactHamiltonianVectorField_standardContactForm_x_y :
    mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) (standardContactForm.contactHamiltonianVectorField fun q ↦ q.1)
        (standardContactForm.contactHamiltonianVectorField fun q ↦ q.2.1) =
      -standardReebField := by
  rw [← isContactForm_standardContactForm.contactHamiltonianVectorField_jacobiBracket
      contDiff_fst.contMDiff contDiff_snd.fst.contMDiff, jacobiBracket_standardContactForm_x_y,
    isContactForm_standardContactForm.contactHamiltonianVectorField_const,
    funext reebVectorField_standardContactForm, neg_one_smul]

/-! ### Changing the contact form to $`2\alpha` -/

/-- The contact form $`\alpha' = 2\alpha` is $`2` times $`dz - x\,dy` at every point, the hypothesis
of the transition laws of {module}`TauCeti.Geometry.Contact.Rescale` for the constant multiplier
$`2`. -/
private theorem two_smul_standardContactForm_val (p : ℝ × ℝ × ℝ) :
    ((2 : ℝ) • standardContactForm).val p = (fun _ ↦ (2 : ℝ)) p • standardContactForm.val p := by
  rw [Submodule.coe_smul, Pi.smul_apply]

/-- *$`X_x` in the trivialization $`\alpha' = 2\alpha`.* The contact Hamiltonian vector field of
$`2x` for $`\alpha' = 2 (dz - x dy)` is $`X_x = -\partial_y`, the field of $`x` for $`dz - x\,dy`
({name}`TauCeti.contactHamiltonianVectorField_standardContactForm_x`). So the section of the contact
line represented by $`x` for $`\alpha` is represented by $`2x`, not by $`x / 2`, for $`\alpha'`. -/
theorem contactHamiltonianVectorField_two_smul_standardContactForm_two_mul_x :
    ((2 : ℝ) • standardContactForm).contactHamiltonianVectorField (fun q ↦ 2 * q.1) =
      standardContactForm.contactHamiltonianVectorField fun q ↦ q.1 := by
  -- `fun q ↦ 2 * q.1` is `(fun _ ↦ 2) * fun q ↦ q.1` by `Pi.mul_def`.
  exact isContactForm_standardContactForm.contactHamiltonianVectorField_of_eq_smul
    contMDiff_const (fun _ ↦ two_ne_zero) two_smul_standardContactForm_val
    (contDiff_fst.contMDiff.mdifferentiable one_ne_zero)

/-- The form $`\alpha' = 2\alpha` takes the value $`2x` on $`X_x = -\partial_y`. -/
theorem two_smul_standardContactForm_apply_contactHamiltonianVectorField_x (p : ℝ × ℝ × ℝ) :
    ((2 : ℝ) • standardContactForm).val p
        ![standardContactForm.contactHamiltonianVectorField (fun q ↦ q.1) p] = 2 * p.1 := by
  rw [Submodule.coe_smul, Pi.smul_apply, smul_apply,
    standardContactForm_apply]
  simp

/-- *The Jacobi bracket in the trivialization $`\alpha' = 2\alpha`.* For $`\alpha' = 2 (dz - x dy)`,
$`\{2x, 2y\}_{\alpha'} = -2 = 2 \{x, y\}_{\alpha}`, as the transition law
$`\{h f, h g\}_{h \alpha} = h \{f, g\}_{\alpha}` requires for $`h = 2`. -/
theorem jacobiBracket_two_smul_standardContactForm_two_mul_x_two_mul_y :
    ((2 : ℝ) • standardContactForm).jacobiBracket (fun q ↦ 2 * q.1) (fun q ↦ 2 * q.2.1) =
      fun _ ↦ -2 := by
  funext p
  have h := isContactForm_standardContactForm.jacobiBracket_of_eq_smul
    contMDiff_const (fun _ ↦ two_ne_zero) two_smul_standardContactForm_val
    (contDiff_fst.contMDiff.mdifferentiable one_ne_zero)
    (contDiff_snd.fst.contMDiff.mdifferentiable one_ne_zero) p
  rw [jacobiBracket_standardContactForm_x_y] at h
  -- The Hamiltonians `fun q ↦ 2 * g q` of the goal are `(fun _ ↦ 2) * g` of `h` by `Pi.mul_def`.
  exact h.trans (by norm_num)

/-- *The rule $`f \mapsto f / h` is wrong.* For $`\alpha' = 2 (dz - x dy)`, the contact Hamiltonian
vector field of $`x / 2` is $`-\frac{1}{4} \partial_y`, not $`X_x = -\partial_y`. -/
theorem contactHamiltonianVectorField_two_smul_standardContactForm_x_div_two (p : ℝ × ℝ × ℝ) :
    (((2 : ℝ) • standardContactForm).contactHamiltonianVectorField (fun q ↦ q.1 / 2) p :
        ℝ × ℝ × ℝ) = (0, -1 / 4, 0) := by
  have hf : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ((1 / 4 : ℝ) • fun q : ℝ × ℝ × ℝ ↦ q.1) :=
    (contDiff_fst.const_smul (1 / 4 : ℝ)).contMDiff.mdifferentiable one_ne_zero
  have h := isContactForm_standardContactForm.contactHamiltonianVectorField_of_eq_smul
    contMDiff_const (fun _ ↦ two_ne_zero) two_smul_standardContactForm_val hf
  have hx : (fun q : ℝ × ℝ × ℝ ↦ q.1 / 2) =
      (fun _ ↦ (2 : ℝ)) * (1 / 4 : ℝ) • fun q : ℝ × ℝ × ℝ ↦ q.1 := by
    funext q
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hx, h, SmoothForm.contactHamiltonianVectorField_const_smul,
    contactHamiltonianVectorField_standardContactForm_x]
  exact (Prod.smul_mk _ _ _).trans (by norm_num)

/-- The field $`-\frac{1}{4} \partial_y` of $`x / 2` for $`\alpha' = 2\alpha` differs from
$`X_x = -\partial_y`, so $`x / 2` does not represent the section of the contact line represented by
$`x` for $`\alpha`. -/
theorem contactHamiltonianVectorField_two_smul_standardContactForm_x_div_two_ne :
    ((2 : ℝ) • standardContactForm).contactHamiltonianVectorField (fun q ↦ q.1 / 2) ≠
      standardContactForm.contactHamiltonianVectorField fun q ↦ q.1 := by
  intro h
  have h0 := congrArg (fun X ↦ (X 0 : ℝ × ℝ × ℝ).2.1) h
  simp only [contactHamiltonianVectorField_two_smul_standardContactForm_x_div_two,
    contactHamiltonianVectorField_standardContactForm_x] at h0
  norm_num at h0

end TauCeti
