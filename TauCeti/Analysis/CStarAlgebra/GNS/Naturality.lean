/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness
public import TauCeti.Algebra.Order.Module.PositiveLinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the GNS construction

For a surjective unital star homomorphism $`\theta` from $`A` to $`B` over $`\mathbb{C}` of unital
C⋆-algebras and a positive functional $`\tau` on $`B`, the GNS data of $`\tau \circ \theta` and of
$`\tau` are unitarily equivalent through $`\hat{a} \mapsto \widehat{\theta(a)}`. A unital star
isomorphism $`\theta` from $`A` to $`B` over $`\mathbb{C}` is the case of
the star homomorphism {name}`StarAlgEquiv.toStarAlgHom` of $`\theta`, surjective by
{name}`AlgEquiv.surjective`. The representation $`a \mapsto \pi_{\tau}(\theta a)` of $`A` on the
GNS space of $`\tau`, with the GNS vector of $`\tau`, is a cyclic vector realization of
$`\tau \circ \theta`, so {name}`PositiveLinearMap.gnsEquiv` gives the unitary. It
intertwines $`\pi_{\tau \circ \theta}(a)` with $`\pi_{\tau}(\theta a)` and preserves the GNS
vectors. Tracial states are the case of interest, but neither the trace property nor
normalization is used.

## Main definitions

* {forward}`PositiveLinearMap.gnsEquivComp`: the unitary from the GNS space of $`\tau \circ \theta`
  to that of $`\tau`.

## Main statements

* {forward}`PositiveLinearMap.gnsEquivComp_apply_coe`: it sends {forward_lean}`â` to
  $`\widehat{\theta(a)}`.
* {forward}`PositiveLinearMap.gnsEquivComp_intertwines`: it intertwines the GNS representations.
* {forward}`PositiveLinearMap.gnsEquivComp_gnsVector`: it preserves the GNS vectors.
* {forward}`PositiveLinearMap.gnsEquivComp_unique`: it is determined by
  $`\hat{a} \mapsto \widehat{\theta(a)}`.

The {name}`symm` versions of the first three describe the inverse unitary.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexOrder

namespace PositiveLinearMap

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ) (θ : A →⋆ₐ[ℂ] B) (hθ : Function.Surjective θ)

omit [PartialOrder A] [StarOrderedRing A] in
include hθ in
/-- The GNS vector of {lean}`τ` is cyclic for the representation $`a \mapsto \pi_{\tau}(\theta a)`
of {lean}`A`. -/
theorem denseRange_gnsStarAlgHom_comp_gnsVector :
    DenseRange fun a : A => (τ.gnsStarAlgHom.comp θ).toNonUnitalStarAlgHom a τ.gnsVector := by
  have h := τ.denseRange_gnsStarAlgHom_gnsVector
  rw [DenseRange, ← hθ.range_comp] at h
  simpa [DenseRange, Function.comp_def] using h

/-- The GNS vector of {lean}`τ` realizes $`\tau \circ \theta` through the representation
$`a \mapsto \pi_{\tau}(\theta a)`. -/
theorem inner_gnsVector_gnsStarAlgHom_comp (a : A) :
    ⟪τ.gnsVector, (τ.gnsStarAlgHom.comp θ).toNonUnitalStarAlgHom a τ.gnsVector⟫_ℂ =
      (τ.comp (PositiveLinearMap.ofClass θ)) a := by
  simp

/-- *Naturality of GNS.* For a surjective unital star homomorphism {lean}`θ : A →⋆ₐ[ℂ] B` and a
positive functional {lean}`τ` on {lean}`B`, the GNS space of $`\tau \circ \theta` is unitarily
equivalent to that of {lean}`τ` through $`\hat{a} \mapsto \widehat{\theta(a)}`, the unitary
{name}`PositiveLinearMap.gnsEquiv` of the cyclic realization $`a \mapsto \pi_{\tau}(\theta a)` with
vector the GNS vector of {lean}`τ`. For a unital star isomorphism {lean}`θ`, take the star algebra
homomorphism underlying $`\theta` and the surjectivity of $`\theta`. -/
def gnsEquivComp : (τ.comp (PositiveLinearMap.ofClass θ)).GNS ≃ₗᵢ[ℂ] τ.GNS :=
  (τ.comp (PositiveLinearMap.ofClass θ)).gnsEquiv
    (τ.gnsStarAlgHom.comp θ).toNonUnitalStarAlgHom τ.gnsVector
    (τ.denseRange_gnsStarAlgHom_comp_gnsVector θ hθ) (τ.inner_gnsVector_gnsStarAlgHom_comp θ)

/-- The naturality unitary sends the class of {lean}`a` to the class of {lean}`θ a`. -/
@[simp]
theorem gnsEquivComp_apply_coe (a : A) :
    τ.gnsEquivComp θ hθ ((τ.comp (PositiveLinearMap.ofClass θ)).toPreGNS a :
      (τ.comp (PositiveLinearMap.ofClass θ)).GNS) = (τ.toPreGNS (θ a) : τ.GNS) := by
  rw [gnsEquivComp, gnsEquiv_apply_coe]
  simp

/-- The naturality unitary intertwines $`\pi_{\tau \circ \theta}(a)` with $`\pi_{\tau}(\theta a)`.
-/
@[simp]
theorem gnsEquivComp_intertwines (a : A) (v : (τ.comp (PositiveLinearMap.ofClass θ)).GNS) :
    τ.gnsEquivComp θ hθ ((τ.comp (PositiveLinearMap.ofClass θ)).gnsNonUnitalStarAlgHom a v) =
      τ.gnsNonUnitalStarAlgHom (θ a) (τ.gnsEquivComp θ hθ v) := by
  rw [gnsEquivComp, gnsEquiv_intertwines]
  simp

/-- The naturality unitary sends the GNS vector of $`\tau \circ \theta` to that of {lean}`τ`. -/
@[simp]
theorem gnsEquivComp_gnsVector :
    τ.gnsEquivComp θ hθ (τ.comp (PositiveLinearMap.ofClass θ)).gnsVector = τ.gnsVector :=
  (τ.comp (PositiveLinearMap.ofClass θ)).gnsEquiv_apply_gnsVector
    (τ.gnsStarAlgHom.comp θ) τ.gnsVector _ _

/-- The inverse naturality unitary sends the class of {lean}`θ a` to the class of {lean}`a`. -/
@[simp]
theorem gnsEquivComp_symm_apply_coe (a : A) :
    (τ.gnsEquivComp θ hθ).symm (τ.toPreGNS (θ a) : τ.GNS) =
      ((τ.comp (PositiveLinearMap.ofClass θ)).toPreGNS a :
        (τ.comp (PositiveLinearMap.ofClass θ)).GNS) := by
  rw [LinearIsometryEquiv.symm_apply_eq, gnsEquivComp_apply_coe]

/-- The inverse naturality unitary intertwines $`\pi_{\tau}(\theta a)` with
$`\pi_{\tau \circ \theta}(a)`. -/
@[simp]
theorem gnsEquivComp_symm_intertwines (a : A) (w : τ.GNS) :
    (τ.gnsEquivComp θ hθ).symm (τ.gnsNonUnitalStarAlgHom (θ a) w) =
      (τ.comp (PositiveLinearMap.ofClass θ)).gnsNonUnitalStarAlgHom a
        ((τ.gnsEquivComp θ hθ).symm w) := by
  rw [LinearIsometryEquiv.symm_apply_eq, gnsEquivComp_intertwines,
    LinearIsometryEquiv.apply_symm_apply]

/-- The inverse naturality unitary sends the GNS vector of {lean}`τ` to that of
$`\tau \circ \theta`. -/
@[simp]
theorem gnsEquivComp_symm_gnsVector :
    (τ.gnsEquivComp θ hθ).symm τ.gnsVector = (τ.comp (PositiveLinearMap.ofClass θ)).gnsVector := by
  rw [LinearIsometryEquiv.symm_apply_eq, gnsEquivComp_gnsVector]

/-- The naturality unitary is the only unitary sending the class of $`a` to the class of
$`\theta a`. -/
theorem gnsEquivComp_unique (U : (τ.comp (PositiveLinearMap.ofClass θ)).GNS ≃ₗᵢ[ℂ] τ.GNS)
    (hU : ∀ a, U ((τ.comp (PositiveLinearMap.ofClass θ)).toGNS a) = τ.toGNS (θ a)) :
    U = τ.gnsEquivComp θ hθ :=
  (τ.comp (PositiveLinearMap.ofClass θ)).gnsEquiv_unique _ _ _ _ U fun a => by
    simpa [toGNS_apply] using hU a

end PositiveLinearMap
