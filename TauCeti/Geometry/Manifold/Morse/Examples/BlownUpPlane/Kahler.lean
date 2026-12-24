/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Kahler
public import TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Rescale
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kähler form of the blown-up plane

The plane blown up at $`[0 : 1 : 0]` is the incidence surface

$`B = \{([z_0 : z_1 : z_2], [w_0 : w_1]) \mid z_0 w_1 = z_2 w_0\} \subseteq \mathbb{C}P^2 \times \mathbb{C}P^1`

({name}`TauCeti.projectiveBlownUpPlane`), a compact complex surface embedded in
$`\mathbb{C}P^2 \times \mathbb{C}P^1`. For a real parameter $`\varepsilon`, the product
$`\mathbb{C}P^2 \times \mathbb{C}P^1` carries the closed two-form

$`\Omega_{\varepsilon} = 2\pi (\operatorname{pr}_1^* \omega_{\mathrm{FS}} + \varepsilon \operatorname{pr}_2^* \omega_{\mathrm{FS}})`

({forward_lean}`TauCeti.projectiveBlownUpPlaneAmbientForm ε`), built from the Fubini–Study forms
$`\omega_{\mathrm{FS}}` of the two factors, normalized to have area one on a projective line
({name}`TauCeti.ComplexProjectiveSpace.projectivizationFubiniStudyForm`). This file shows that for
$`0 < \varepsilon` its restriction to $`B`
({forward_lean}`TauCeti.projectiveBlownUpPlaneKahlerForm ε`) is a Kähler form for the complex
structure of $`B` ({forward}`TauCeti.isKahler_projectiveBlownUpPlaneKahlerForm`), and in particular
a symplectic form ({forward}`TauCeti.isSymplectic_projectiveBlownUpPlaneKahlerForm`).

The proof is the positivity of the product form on the complex submanifold $`B`. For
$`0 < \varepsilon`, the form $`\Omega_{\varepsilon}` is a positive combination of Kähler forms on
the factors, so it is closed and compatible with the product complex structure of
$`\mathbb{C}P^2 \times \mathbb{C}P^1`
({forward}`TauCeti.compatible_projectiveBlownUpPlaneAmbientForm`). The inclusion of $`B` is
holomorphic with injective real derivative, since $`B` is an embedded complex submanifold, so the
restriction of $`\Omega_{\varepsilon}` is closed and compatible with the complex structure of $`B`
({name}`TauCeti.SmoothTwoForm.Compatible.mpullback`).

The hypothesis $`0 < \varepsilon` cannot be dropped. For $`\varepsilon = 0` the restricted form
vanishes on the tangent lines of the exceptional sphere $`E = \{[0 : 1 : 0]\} \times \mathbb{C}P^1`,
which the projection to $`\mathbb{C}P^2` collapses to a point; for $`\varepsilon < 0` it is negative
on them.

The factor $`2\pi` and the weight $`\varepsilon` are the normalization under which the
circle-invariant height
{name (scope := "TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Morse")}`TauCeti.projectiveBlownUpPlaneHeight`
at ε of {module -checked}`TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Morse` is the moment
map of the circle action
$`t \cdot ([z_0 : z_1 : z_2], [w_0 : w_1]) = ([e^{it} z_0 : z_1 : e^{-it} z_2], [e^{it} w_0 : e^{-it} w_1])`
({name}`TauCeti.projectiveBlownUpPlaneCircleDiffeomorph`); that is proved in
{module -checked}`TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.MomentMap`, and the
statements here concern only the Kähler property of the form.

## Main declarations

* {forward}`TauCeti.projectiveBlownUpPlaneAmbientForm`: the form $`\Omega_{\varepsilon}` on
  $`\mathbb{C}P^2 \times \mathbb{C}P^1`.
* {forward}`TauCeti.compatible_projectiveBlownUpPlaneAmbientForm`: for $`0 < \varepsilon` it is
  compatible with the product complex structure.
* {forward}`TauCeti.isPseudoholomorphic_subtypeVal_projectiveBlownUpPlane`: the inclusion of $`B` is
  pseudoholomorphic for the product complex structure.
* {forward}`TauCeti.projectiveBlownUpPlaneKahlerForm`: the restriction of $`\Omega_{\varepsilon}` to
  the blown-up plane.
* {forward}`TauCeti.isKahler_projectiveBlownUpPlaneKahlerForm`: for $`0 < \varepsilon` the
  restriction is Kähler.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Section 7.1 (the Kähler forms of complex blow-ups).
* Daniel Huybrechts, _Complex Geometry: An Introduction_, Universitext, Springer, 2005,
  Section 3.1 (complex submanifolds of Kähler manifolds are Kähler).
-/

public section

open Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open ComplexProjectiveSpace SmoothAlmostComplexStructure

variable {ε : ℝ}

/-- The form
$`\Omega_{\varepsilon} = 2\pi (\operatorname{pr}_1^* \omega_{\mathrm{FS}} + \varepsilon \operatorname{pr}_2^* \omega_{\mathrm{FS}})`
on $`\mathbb{C}P^2 \times \mathbb{C}P^1`, built from the Fubini–Study forms of the two factors,
which have area one on a projective line. -/
def projectiveBlownUpPlaneAmbientForm (ε : ℝ) :
    SmoothTwoForm (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ))
      (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) :=
  (2 * Real.pi) • (projectivizationFubiniStudyForm 2).prod (ε • projectivizationFubiniStudyForm 1)

/-- The form $`\Omega_{\varepsilon}` is $`2\pi` times the product of $`\omega_{\mathrm{FS}}` and
$`\varepsilon \omega_{\mathrm{FS}}`. -/
theorem projectiveBlownUpPlaneAmbientForm_def (ε : ℝ) :
    projectiveBlownUpPlaneAmbientForm ε =
      (2 * Real.pi) •
        (projectivizationFubiniStudyForm 2).prod (ε • projectivizationFubiniStudyForm 1) :=
  (rfl)

/-- The form $`\Omega_{\varepsilon}` evaluates on two tangent vectors of
$`\mathbb{C}P^2 \times \mathbb{C}P^1` as $`2\pi` times the sum of the Fubini–Study form on their
$`\mathbb{C}P^2` components and {lean}`ε` times the Fubini–Study form on their $`\mathbb{C}P^1`
components. -/
theorem eval₂_projectiveBlownUpPlaneAmbientForm (p : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ))
    (v w : TangentSpace (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) p) :
    (projectiveBlownUpPlaneAmbientForm ε).eval₂ p v w =
      2 * Real.pi *
        ((projectivizationFubiniStudyForm 2).eval₂ p.1 (Manifold.tangentSpaceProdEquiv p v).1
            (Manifold.tangentSpaceProdEquiv p w).1 +
          ε * (projectivizationFubiniStudyForm 1).eval₂ p.2 (Manifold.tangentSpaceProdEquiv p v).2
            (Manifold.tangentSpaceProdEquiv p w).2) := by
  rw [projectiveBlownUpPlaneAmbientForm, SmoothForm.eval₂_smul, SmoothTwoForm.eval₂_prod,
    SmoothForm.eval₂_smul, smul_eq_mul, smul_eq_mul]

/-- The form $`\Omega_{\varepsilon}` on $`\mathbb{C}P^2 \times \mathbb{C}P^1` is closed. -/
theorem isClosed_projectiveBlownUpPlaneAmbientForm (ε : ℝ) :
    (projectiveBlownUpPlaneAmbientForm ε).IsClosed :=
  (SmoothTwoForm.isClosed_prod (isKahler_projectivizationFubiniStudyForm 2).isClosed
    ((isKahler_projectivizationFubiniStudyForm 1).isClosed.smul ε)).smul _

/-- *The form $`\Omega_{\varepsilon}` is compatible with the complex structure of
$`\mathbb{C}P^2 \times \mathbb{C}P^1`* for $`0 < \varepsilon`: it is a positive combination of the
Kähler forms of the two factors. -/
theorem compatible_projectiveBlownUpPlaneAmbientForm (hε : 0 < ε) :
    (projectiveBlownUpPlaneAmbientForm ε).Compatible
      ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
        (ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ)))) :=
  (compatible_prod (isKahler_projectivizationFubiniStudyForm 2).compatible
    ((isKahler_projectivizationFubiniStudyForm 1).compatible.smul hε)).smul
      (mul_pos two_pos Real.pi_pos)

/-- *The Kähler form of the blown-up plane*: the restriction of the form
$`\Omega_{\varepsilon} = 2\pi (\operatorname{pr}_1^* \omega_{\mathrm{FS}} + \varepsilon \operatorname{pr}_2^* \omega_{\mathrm{FS}})`
of $`\mathbb{C}P^2 \times \mathbb{C}P^1` to the blown-up plane
$`B \subseteq \mathbb{C}P^2 \times \mathbb{C}P^1`, along its inclusion. -/
def projectiveBlownUpPlaneKahlerForm (ε : ℝ) :
    SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) projectiveBlownUpPlane :=
  SmoothForm.mpullback Subtype.val
    (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).contMDiff
    (projectiveBlownUpPlaneAmbientForm ε)

/-- The Kähler form of the blown-up plane is the pullback of $`\Omega_{\varepsilon}` along the
inclusion. -/
theorem projectiveBlownUpPlaneKahlerForm_def (ε : ℝ) :
    projectiveBlownUpPlaneKahlerForm ε =
      SmoothForm.mpullback Subtype.val
        (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).contMDiff
        (projectiveBlownUpPlaneAmbientForm ε) :=
  (rfl)

/-- The Kähler form of the blown-up plane evaluates as $`\Omega_{\varepsilon}` on the images of
tangent vectors in $`\mathbb{C}P^2 \times \mathbb{C}P^1`. -/
theorem eval₂_projectiveBlownUpPlaneKahlerForm (x : projectiveBlownUpPlane)
    (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    (projectiveBlownUpPlaneKahlerForm ε).eval₂ x v w =
      (projectiveBlownUpPlaneAmbientForm ε).eval₂ x
        (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) Subtype.val x v)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) Subtype.val x w) :=
  SmoothForm.eval₂_mpullback _ _ _ x v w

/-- The inclusion of the blown-up plane into $`\mathbb{C}P^2 \times \mathbb{C}P^1` is
pseudoholomorphic for the complex structure of $`B` and the product complex structure: its two
components are holomorphic. -/
theorem isPseudoholomorphic_subtypeVal_projectiveBlownUpPlane :
    IsPseudoholomorphic (ofComplexManifold (ℂ × ℂ) projectiveBlownUpPlane)
      ((ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))).prod
        (ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))))
      (Subtype.val : projectiveBlownUpPlane → ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) := by
  have hval := (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane ∞).contMDiff
  exact isPseudoholomorphic_prod_iff.2
    ⟨isPseudoholomorphic_ofComplexManifold_iff.2 ((contMDiff_fst.comp hval).mdifferentiable
      (by simp)), isPseudoholomorphic_ofComplexManifold_iff.2
      ((contMDiff_snd.comp hval).mdifferentiable (by simp))⟩

/-- *The blown-up plane is Kähler.* For $`0 < \varepsilon`, the restriction to the blown-up plane
$`B \subseteq \mathbb{C}P^2 \times \mathbb{C}P^1` of the form
$`\Omega_{\varepsilon} = 2\pi (\operatorname{pr}_1^* \omega_{\mathrm{FS}} + \varepsilon \operatorname{pr}_2^* \omega_{\mathrm{FS}})`
is a Kähler form for the complex structure of $`B`: it is closed, and positive on the complex lines
of $`B` because $`\Omega_{\varepsilon}` is positive on the complex lines of
$`\mathbb{C}P^2 \times \mathbb{C}P^1`. -/
theorem isKahler_projectiveBlownUpPlaneKahlerForm (hε : 0 < ε) :
    (projectiveBlownUpPlaneKahlerForm ε).IsKahler
      (ofComplexManifold (ℂ × ℂ) projectiveBlownUpPlane) :=
  SmoothTwoForm.isKahler_ofComplexManifold_iff.2
    ⟨(isClosed_projectiveBlownUpPlaneAmbientForm ε).mpullback _ _,
      (compatible_projectiveBlownUpPlaneAmbientForm hε).mpullback _
        isPseudoholomorphic_subtypeVal_projectiveBlownUpPlane
        ((isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).isImmersion.mfderiv_injective
          (by simp))⟩

/-- *The blown-up plane is symplectic.* For $`0 < \varepsilon`, the restriction of
$`\Omega_{\varepsilon} = 2\pi (\operatorname{pr}_1^* \omega_{\mathrm{FS}} + \varepsilon \operatorname{pr}_2^* \omega_{\mathrm{FS}})`
to the blown-up plane is a symplectic form. -/
theorem isSymplectic_projectiveBlownUpPlaneKahlerForm (hε : 0 < ε) :
    (projectiveBlownUpPlaneKahlerForm ε).IsSymplectic :=
  (isKahler_projectiveBlownUpPlaneKahlerForm hε).isSymplectic

end TauCeti
