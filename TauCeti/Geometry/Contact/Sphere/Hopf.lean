/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Flow
public import TauCeti.Geometry.Contact.Sphere
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Reeb flow of the standard contact sphere is the Hopf flow

Give $`\mathbb{C}^{\iota}` its standard symplectic form $`\Omega = 2 \Sigma_j dx_j \land dy_j`, that
is $`\Omega(v, w) = 2 \operatorname{Im} \langle v, w \rangle_{\mathbb{C}}`. The restriction
$`\alpha = \lambda|_S` of its radial primitive $`\lambda_z(v) = \Omega(z, v) / 2` to the unit sphere
$`S \subset \mathbb{C}^{\iota}` is the standard contact form $`\Sigma_j (x_j \, dy_j - y_j \, dx_j)`
({name}`TauCeti.SymplecticForm.sphereContactForm`). Since
$`\Omega(u, (i / 2) v) = \langle u, v \rangle`, its Reeb vector field is $`z \mapsto i z`
({forward}`TauCeti.SymplecticForm.mvfderiv_reebVectorField_sphereContactForm_eq_I_smul`): the
generator of the circle action $`z \mapsto e^{it} z` whose orbits are the fibres of the Hopf
fibration.

This file shows that the Reeb flow of $`\alpha` is this circle action. The integral curves of the
Reeb vector field are exactly the curves $`t \mapsto e^{it} z`
({forward}`TauCeti.SymplecticForm.isMIntegralCurve_reebVectorField_sphereContactForm_iff_eq_circleExp_smul`),
so the Reeb flow is the Hopf flow, $`\varphi_t(z) = e^{it} z`
({forward}`TauCeti.SymplecticForm.reebFlow_sphereContactForm_apply`), and every Reeb orbit is closed
with the periods $`2\pi k`, $`k \in \mathbb{Z}`, and no others
({forward}`TauCeti.SymplecticForm.periodic_reebFlow_sphereContactForm_iff`). These are the instances
$`c = 2` of the description of the Reeb orbits of the unit sphere for a scale $`c` with
$`\Omega(v, J w) = c \langle v, w \rangle`
({name}`TauCeti.SymplecticForm.isMIntegralCurve_reebVectorField_sphereContactForm_iff`,
{name}`TauCeti.SymplecticForm.periodic_iff_of_isMIntegralCurve_reebVectorField_sphereContactForm`),
with $`J` the multiplication by $`i`. For the Kähler form
$`\operatorname{Im} \langle v, w \rangle_{\mathbb{C}}`, half of $`\Omega`, the Reeb field doubles
and the periods halve.

## Main results

* {forward}`TauCeti.SymplecticForm.mvfderiv_reebVectorField_sphereContactForm_eq_I_smul`: the Reeb
  vector field of the standard contact sphere is $`z \mapsto i z`.
* {forward}`TauCeti.SymplecticForm.isMIntegralCurve_reebVectorField_sphereContactForm_iff_eq_circleExp_smul`:
  its integral curves are the Hopf circles $`t \mapsto e^{it} z`.
* {forward}`TauCeti.SymplecticForm.reebFlow_sphereContactForm_apply`: its Reeb flow is the Hopf
  flow.
* {forward}`TauCeti.SymplecticForm.periodic_reebFlow_sphereContactForm_iff`: every Reeb orbit is
  closed, with the periods $`2\pi k` and no others.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Example 2.1.7 (the standard contact structure on $`S^{2n+1}`) and Section 1.1 (Reeb vector
  fields).
-/

public section

open Function Metric Module Real
open scoped Manifold InnerProductSpace RealInnerProductSpace

namespace TauCeti.SymplecticForm

variable {ι : Type*} [Fintype ι] {d : ℕ} [Fact (finrank ℝ (EuclideanSpace ℂ ι) = d + 1)]
  {Ω : SymplecticForm (EuclideanSpace ℂ ι)}

/-- For $`\Omega = 2 \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`, multiplication by
$`i` is a complex structure whose metric $`\Omega(\cdot, i \cdot)` is twice the real inner product.
-/
private theorem apply_ofComplexModule_eq_two_mul_inner (hΩ : ∀ v w, Ω v w = 2 * (⟪v, w⟫_ℂ).im)
    (v w : EuclideanSpace ℂ ι) :
    Ω v (AlmostComplexStructure.ofComplexModule (EuclideanSpace ℂ ι) w) = 2 * ⟪v, w⟫ := by
  rw [AlmostComplexStructure.ofComplexModule_apply, hΩ, inner_smul_right, Complex.I_mul_im,
    EuclideanSpace.real_inner_eq_re_inner]

/-- *The Reeb vector field of the standard contact sphere is $`z \mapsto i z`.* For
$`\Omega(v, w) = 2 \operatorname{Im} \langle v, w \rangle_{\mathbb{C}}`, the Reeb vector field of
the contact form $`\lambda|_S` of the unit sphere of $`\mathbb{C}^{\iota}` reads in
$`\mathbb{C}^{\iota}` as $`z \mapsto i z`, the generator of the Hopf circle action
$`z \mapsto e^{it} z`. -/
theorem mvfderiv_reebVectorField_sphereContactForm_eq_I_smul
    (hΩ : ∀ v w, Ω v w = 2 * (⟪v, w⟫_ℂ).im) (z : sphere (0 : EuclideanSpace ℂ ι) 1) :
    mvfderiv (𝓡 d) ((↑) : sphere (0 : EuclideanSpace ℂ ι) 1 → EuclideanSpace ℂ ι) z
      ((Ω.sphereContactForm d).reebVectorField z) = Complex.I • (z : EuclideanSpace ℂ ι) := by
  rw [Ω.mvfderiv_reebVectorField_sphereContactForm
      (apply_inv_smul_apply_eq_inner_of_apply_apply_eq_mul_inner
        (apply_ofComplexModule_eq_two_mul_inner hΩ)) z, smul_smul, mul_inv_cancel₀ two_ne_zero,
    one_smul, AlmostComplexStructure.ofComplexModule_apply]

/-- *The Reeb orbits of the standard contact sphere are the Hopf circles.* For
$`\Omega(v, w) = 2 \operatorname{Im} \langle v, w \rangle_{\mathbb{C}}`, a curve {lean}`γ` on the
unit sphere of $`\mathbb{C}^{\iota}` is an integral curve of the Reeb vector field of the contact
form $`\lambda|_S` exactly when $`\gamma(t) = e^{it} \gamma(0)` for all $`t`. -/
theorem isMIntegralCurve_reebVectorField_sphereContactForm_iff_eq_circleExp_smul
    (hΩ : ∀ v w, Ω v w = 2 * (⟪v, w⟫_ℂ).im) {γ : ℝ → sphere (0 : EuclideanSpace ℂ ι) 1} :
    IsMIntegralCurve γ (Ω.sphereContactForm d).reebVectorField ↔
      ∀ t, γ t = Circle.exp t • γ 0 := by
  rw [isMIntegralCurve_reebVectorField_sphereContactForm_iff
    (apply_ofComplexModule_eq_two_mul_inner hΩ)]
  refine forall_congr' fun t ↦ ?_
  -- `e^{it} z = cos t • z + sin t • (i z)`.
  have h : ((Circle.exp t • γ 0 : sphere (0 : EuclideanSpace ℂ ι) 1) : EuclideanSpace ℂ ι) =
      Real.cos t • (γ 0 : EuclideanSpace ℂ ι) +
        Real.sin t • (Complex.I • (γ 0 : EuclideanSpace ℂ ι)) := by
    simp [Circle.smul_def, Complex.exp_mul_I, add_smul, mul_smul, ← Complex.coe_smul]
  rw [Subtype.ext_iff, h, AlmostComplexStructure.ofComplexModule_apply, div_self two_ne_zero,
    one_mul]

/-- *The Reeb flow of the standard contact sphere is the Hopf flow.* For
$`\Omega(v, w) = 2 \operatorname{Im} \langle v, w \rangle_{\mathbb{C}}`, the time-{lean}`t` map of
the Reeb flow of the contact form $`\lambda|_S` of the unit sphere of $`\mathbb{C}^{\iota}` is the
rotation $`z \mapsto e^{it} z`. -/
theorem reebFlow_sphereContactForm_apply (hΩ : ∀ v w, Ω v w = 2 * (⟪v, w⟫_ℂ).im)
    (hα : (Ω.sphereContactForm d).IsContactForm)
    (hc : IsCompleteVectorField (Ω.sphereContactForm d).reebVectorField) (t : ℝ)
    (z : sphere (0 : EuclideanSpace ℂ ι) 1) :
    hα.reebFlow hc t z = Circle.exp t • z := by
  have h0 : Circle.exp 0 • z = z := Subtype.ext (by simp)
  have hγ : IsMIntegralCurve (fun t ↦ Circle.exp t • z) (Ω.sphereContactForm d).reebVectorField :=
    (isMIntegralCurve_reebVectorField_sphereContactForm_iff_eq_circleExp_smul hΩ).2 fun t ↦ by
      rw [h0]
  have h := hα.reebFlow_eq_of_isMIntegralCurve hc hγ t
  rwa [h0] at h

/-- *The Reeb orbits of the standard contact sphere have period $`2\pi`.* For
$`\Omega(v, w) = 2 \operatorname{Im} \langle v, w \rangle_{\mathbb{C}}`, every orbit of the Reeb
flow of the contact form $`\lambda|_S` of the unit sphere of $`\mathbb{C}^{\iota}` has period
{lean}`T` exactly when {lean}`T` is an integer multiple of $`2\pi`. -/
theorem periodic_reebFlow_sphereContactForm_iff (hΩ : ∀ v w, Ω v w = 2 * (⟪v, w⟫_ℂ).im)
    (hα : (Ω.sphereContactForm d).IsContactForm)
    (hc : IsCompleteVectorField (Ω.sphereContactForm d).reebVectorField)
    (z : sphere (0 : EuclideanSpace ℂ ι) 1) (T : ℝ) :
    Periodic (fun t ↦ hα.reebFlow hc t z) T ↔ ∃ k : ℤ, T = k * (2 * π) :=
  periodic_iff_of_isMIntegralCurve_reebVectorField_sphereContactForm
    (apply_ofComplexModule_eq_two_mul_inner hΩ) (hα.isMIntegralCurve_reebFlow hc z) T

end TauCeti.SymplecticForm
