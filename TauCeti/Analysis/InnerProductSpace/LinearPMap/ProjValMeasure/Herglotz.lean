/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pick.Herglotz.Finite
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import scripts.DocRoles

set_option doc.verso true

/-!
# The Herglotz measure of a resolvent matrix element

Let $`A` be a self-adjoint partial linear map on a complex Hilbert space and $`v` a vector. In the
resolvent convention $`(A - z)^{-1} = -R(z)`, where $`R(z) = (z - A)^{-1}` is
{name}`LinearPMap.resolvent`, the function $`F_v(z) = \langle v, (A - z)^{-1} v \rangle` is the
resolvent transform of the diagonal spectral measure $`\mu_v` of $`A`
({name}`IsSelfAdjoint.neg_inner_resolvent_apply_eq_resolventTransform`). It has nonnegative
imaginary part on the upper half-plane and $`y \|F_v(i y)\| \le \mu_v(\mathbb{R})`, so in every
Herglotz representation
$`F_v(z) = a + b z + \int \left((t - z)^{-1} - \frac{t}{1 + t^2}\right) d\nu(t)` with $`\nu` of
finite weighted mass $`\int (1 + t^2)^{-1} \, d\nu < \infty`, the measure $`\nu` is finite and
$`F_v` is its resolvent transform. By Stieltjes inversion the measure is then $`\mu_v`
({forward}`IsSelfAdjoint.eq_spectralPVM_diag_of_eq_subtractedResolventKernel_add`).

Polarization then reconstructs the whole spectral measure from these Herglotz measures: if $`\nu_v`
is the Herglotz measure of $`F_v` for every $`v`, then for every Borel set $`B`
$`\langle \psi, P_A(B) \xi \rangle = \frac{1}{4} \left(\nu_{\xi+\psi}(B) + i \nu_{\xi+i\psi}(B) - \nu_{\xi-\psi}(B) - i \nu_{\xi-i\psi}(B)\right)`
({forward}`IsSelfAdjoint.inner_spectralPVM_proj_eq_of_eq_subtractedResolventKernel_add`).

## References

* G. Teschl, _Mathematical Methods in Quantum Mechanics_, §3.4, Theorem 3.20 and the discussion of
  spectral measures there.
* N. I. Akhiezer, _The Classical Moment Problem_, §3.1, for Stieltjes inversion.
-/

public section

noncomputable section

open Complex MeasureTheory TauCeti Filter
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- *The Herglotz measure of a resolvent matrix element is the spectral measure.* If
$`\langle v, (A - z)^{-1} v \rangle = a + b z + \int \left((t - z)^{-1} - \frac{t}{1 + t^2}\right) d\nu(t)`
on the upper half-plane, with $`\nu` of finite weighted mass, then $`\nu` is the diagonal spectral
measure $`\mu_v` of {lean}`A`.
-/
theorem _root_.IsSelfAdjoint.eq_spectralPVM_diag_of_eq_subtractedResolventKernel_add
    (hA : IsSelfAdjoint A) (v : H) {a b : ℝ} {nu : Measure ℝ}
    (hnu : ∫⁻ t, ENNReal.ofReal (1 + t ^ 2)⁻¹ ∂nu < ⊤)
    (hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      -⟪v, A.resolvent z v⟫_ℂ = a + b * z + ∫ t, subtractedResolventKernel z t ∂nu) :
    nu = (A.spectralPVM hA).diag v := by
  set μ := (A.spectralPVM hA).diag v
  have hF (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
      -⟪v, A.resolvent z v⟫_ℂ = resolventTransform μ z :=
    hA.neg_inner_resolvent_apply_eq_resolventTransform
      (hA.mem_continuousResolventSet_of_im_ne_zero (ne_of_gt hz)) v
  have hbound : ∀ᶠ y : ℝ in atTop, y * ‖-⟪v, A.resolvent (y * I) v⟫_ℂ‖ ≤ μ.real Set.univ := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [hF _ (by simpa using hy)]
    exact mul_norm_resolventTransform_ofReal_mul_I_le hy
  have := isFiniteMeasure_of_eq_subtractedResolventKernel_add_of_bound hnu hrep
    (eventually_mul_abs_im_le_of_mul_norm_le hbound)
  have hm := eq_resolventTransform_of_eq_subtractedResolventKernel_add_of_bound hrep hbound
  exact Measure.ext_of_resolventTransform fun z hz ↦ (hm z hz).symm.trans (hF z hz)

/-- *Polarization reconstructs the spectral measure from the Herglotz measures.* If for every vector
$`v` the resolvent matrix element $`\langle v, (A - z)^{-1} v \rangle` has a Herglotz representation
$`a(v) + b(v) z + \int \left((t - z)^{-1} - \frac{t}{1 + t^2}\right) d\nu_v(t)` on the upper
half-plane, with $`\nu_v` of finite weighted mass, then every matrix element of the spectral
projection $`P_A(B)` is the polarization
$`\frac{1}{4} \left(\nu_{\xi+\psi}(B) + i \nu_{\xi+i\psi}(B) - \nu_{\xi-\psi}(B) - i \nu_{\xi-i\psi}(B)\right)`.
-/
theorem _root_.IsSelfAdjoint.inner_spectralPVM_proj_eq_of_eq_subtractedResolventKernel_add
    (hA : IsSelfAdjoint A) {a b : H → ℝ} {nu : H → Measure ℝ}
    (hnu : ∀ v, ∫⁻ t, ENNReal.ofReal (1 + t ^ 2)⁻¹ ∂nu v < ⊤)
    (hrep : ∀ v, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      -⟪v, A.resolvent z v⟫_ℂ = a v + b v * z + ∫ t, subtractedResolventKernel z t ∂nu v)
    (ψ ξ : H) {B : Set ℝ} (hB : MeasurableSet B) :
    ⟪ψ, (A.spectralPVM hA).proj B hB ξ⟫_ℂ =
      (1 / 4 : ℂ) * ((nu (ξ + ψ)).real B + I * (nu (ξ + I • ψ)).real B -
        (nu (ξ - ψ)).real B - I * (nu (ξ - I • ψ)).real B) := by
  have hdiag (v : H) : nu v = (A.spectralPVM hA).diag v :=
    hA.eq_spectralPVM_diag_of_eq_subtractedResolventKernel_add v (hnu v) (hrep v)
  rw [(A.spectralPVM hA).inner_proj_eq_polarization ψ ξ B hB]
  simp only [hdiag]

end LinearPMap
