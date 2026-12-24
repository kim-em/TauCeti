/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fubini–Study form is Kähler, on both models of complex projective space

The Fubini–Study form $`\omega_{\mathrm{FS}}` of the sphere-quotient model
{forward_lean}`TauCeti.ComplexProjectiveSpace n` of $`\mathrm{CP}^n`
({name}`TauCeti.ComplexProjectiveSpace.fubiniStudyForm`) is closed and compatible with the complex
structure, hence a Kähler form ({forward}`TauCeti.ComplexProjectiveSpace.isKahler_fubiniStudyForm`).

Maps given by homogeneous polynomials, and complex submanifolds cut out by homogeneous equations,
live on the projectivization $`\mathbb{P}_{\mathbb{C}}(\operatorname{Fin}(n + 1) \to \mathbb{C})`.
This file transports $`\omega_{\mathrm{FS}}` to it along the biholomorphism
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` between the two models: the form
{forward_lean}`TauCeti.ComplexProjectiveSpace.projectivizationFubiniStudyForm n` is the pullback of
$`\omega_{\mathrm{FS}}` along the inverse biholomorphism, and it is a Kähler form on
$`\mathbb{P}_{\mathbb{C}}(\operatorname{Fin}(n + 1) \to \mathbb{C})`
({forward}`TauCeti.ComplexProjectiveSpace.isKahler_projectivizationFubiniStudyForm`). With
{name}`TauCeti.SmoothTwoForm.IsKahler.mpullback_ofComplexManifold`, its restrictions to complex
submanifolds of projective spaces and of their products are Kähler.

## Main declarations

* {forward}`TauCeti.ComplexProjectiveSpace.isKahler_fubiniStudyForm`: $`\omega_{\mathrm{FS}}` is
  Kähler on $`\mathrm{CP}^n`.
* {forward}`TauCeti.ComplexProjectiveSpace.projectivizationFubiniStudyForm`: the Fubini–Study form
  of the projectivization $`\mathbb{P}_{\mathbb{C}}(\operatorname{Fin}(n + 1) \to \mathbb{C})`.
* {forward}`TauCeti.ComplexProjectiveSpace.isKahler_projectivizationFubiniStudyForm`: it is Kähler.

## References

* Daniel Huybrechts, _Complex Geometry: An Introduction_, Universitext, Springer, 2005,
  Example 3.1.9 (iii) (the Fubini–Study form is Kähler).
-/

public section

open scoped ContDiff Manifold LinearAlgebra.Projectivization TauCeti.ComplexManifold

noncomputable section

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

variable (n) in
/-- *The Fubini–Study form is Kähler*: it is closed, and compatible with the complex structure of
$`\mathrm{CP}^n`. -/
theorem isKahler_fubiniStudyForm :
    (fubiniStudyForm n).IsKahler
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (ComplexProjectiveSpace n)) :=
  SmoothTwoForm.isKahler_ofComplexManifold_iff.2
    ⟨(isSymplectic_fubiniStudyForm (n := n)).isClosed, compatible_fubiniStudyForm⟩

variable (n) in
/-- *The Fubini–Study form of the projectivization* {lean}`ℙ ℂ (Fin (n + 1) → ℂ)`: the pullback of
the Fubini–Study form $`\omega_{\mathrm{FS}}` of the sphere-quotient model $`\mathrm{CP}^n` along
the inverse of the biholomorphism {name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`,
which sends the class of a unit vector to the line it spans. -/
def projectivizationFubiniStudyForm : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) :=
  SmoothForm.mpullback (homeomorphProjectivization n).symm
    (contMDiff_homeomorphProjectivization_symm_real n ∞) (fubiniStudyForm n)

variable (n) in
/-- The Fubini–Study form of the projectivization is the pullback of $`\omega_{\mathrm{FS}}` along
the inverse of {name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`. -/
theorem projectivizationFubiniStudyForm_def :
    projectivizationFubiniStudyForm n =
      SmoothForm.mpullback (homeomorphProjectivization n).symm
        (contMDiff_homeomorphProjectivization_symm_real n ∞) (fubiniStudyForm n) :=
  (rfl)

/-- The Fubini–Study form of the projectivization evaluates as $`\omega_{\mathrm{FS}}` on the images
of tangent vectors in the sphere-quotient model. -/
theorem eval₂_projectivizationFubiniStudyForm (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (v w : TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    (projectivizationFubiniStudyForm n).eval₂ x v w =
      (fubiniStudyForm n).eval₂ ((homeomorphProjectivization n).symm x)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (homeomorphProjectivization n).symm x v)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (homeomorphProjectivization n).symm x w) :=
  SmoothForm.eval₂_mpullback _ _ _ x v w

variable (n) in
/-- *The Fubini–Study form of the projectivization is Kähler*: it is the pullback of the Kähler
form $`\omega_{\mathrm{FS}}` of $`\mathrm{CP}^n` along a biholomorphism. -/
theorem isKahler_projectivizationFubiniStudyForm :
    (projectivizationFubiniStudyForm n).IsKahler
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ))) := by
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (homeomorphProjectivization n).symm := by
    simpa only [coe_diffeomorphProjectivization_symm] using
      (diffeomorphProjectivization n ∞).symm.isLocalDiffeomorph.restrictScalars ℝ
  exact (isKahler_fubiniStudyForm n).mpullback_ofComplexManifold _
    ((contMDiff_homeomorphProjectivization_symm (n := n) ∞).mdifferentiable (by simp))
    fun x ↦ ((hloc x).isInvertible_mfderiv (by simp)).injective

end TauCeti.ComplexProjectiveSpace
