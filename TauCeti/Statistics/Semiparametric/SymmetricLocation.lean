/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Experiments.Location
public import TauCeti.Statistics.Semiparametric.ScoreSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The efficient score of the symmetric location model

Consider the observations $`X = \theta + e` on the line, where the error $`e` has an unknown density
$`\eta` that is symmetric about $`0`. The score for the center of symmetry $`\theta` is the location
score $`-(\eta' / \eta) (x - \theta)`, an odd function of $`x - \theta`, while the perturbations of
$`\eta` within the symmetric densities have scores that are even functions of $`x - \theta`. The
reflection $`x \mapsto 2 \theta - x` preserves the law of $`X`, so even and odd functions are
orthogonal in $`L^2`. The efficient score for $`\theta` is therefore the location score itself, and
the efficient information is the Fisher information for location $`\int \eta'^2 / \eta`: not knowing
the shape of the symmetric density costs no information.

The proof applies {name}`MeasureTheory.Measure.efficientScore_eq_self_of_measurePreserving` to this
reflection.

## Main results

* {forward}`TauCeti.efficientScore_symmetricLocation`: in the symmetric location model the efficient
  score is the location score, and the efficient information is the Fisher information for location.

## References

* A. W. van der Vaart, _Asymptotic Statistics_, Cambridge University Press, 1998, Example 25.27,
  p. 370.

The argument is adapted from B. Braams, lean-CKSD ({url}`https://github.com/bjbraams/lean-CKSD`),
the file CKSD/Asymptotics/Semiparametric.lean (the source's lemma that the reflection preserves the
location law, the source's lemma that the efficient score of the location score is the location
score).
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace

namespace TauCeti

/-- *Symmetric location* (van der Vaart, Example 25.27). Let {lean}`η` be an even probability
density on $`\mathbb{R}` with an odd derivative {lean}`η'`, and let {lean}`ℓ` be the $`L^2` class of
the location score $`x \mapsto -(\eta' / \eta) (x - \theta)` under the law with density
$`\eta (x - \theta)`. For every set {lean}`N` of nuisance scores that are even functions of
$`x - \theta`, the efficient score of {lean}`ℓ` is {lean}`ℓ`, and the efficient information is the
Fisher information for location $`\int \eta'^2 / \eta`.

Only the symmetries are used: the statement does not assume that {lean}`η` has integral $`1`, nor
that {lean}`η'` is its derivative. -/
theorem efficientScore_symmetricLocation {η η' : ℝ → ℝ} (hm : AEMeasurable η volume)
    (hη : 0 ≤ᵐ[volume] η) (hsymm : ∀ᵐ x, η (-x) = η x) (hodd : ∀ᵐ x, η' (-x) = -η' x) {θ : ℝ}
    {ℓ : Lp ℝ 2 (locationLaw η θ)}
    (hℓ : ℓ =ᵐ[locationLaw η θ] fun x ↦ -(η' (x - θ) / η (x - θ)))
    {N : Set (Lp ℝ 2 (locationLaw η θ))}
    (hN : ∀ u ∈ N, ∃ g : ℝ → ℝ, (∀ x, g (-x) = g x) ∧ u =ᵐ[locationLaw η θ] fun x ↦ g (x - θ))
    (ι : Type*) :
    efficientScore _ N ℓ = ℓ ∧
      efficientInformationMatrix _ N (fun _ : ι ↦ ℓ) =
        Matrix.of fun _ _ ↦ ∫ x, η' x ^ 2 / η x := by
  have hT := measurePreserving_sub_left_locationLaw hsymm θ
  have hθ (x : ℝ) : 2 * θ - x - θ = -(x - θ) := by ring
  -- The location score changes sign under the reflection `x ↦ 2 * θ - x`.
  have hℓT : ℓ ∘ (2 * θ - ·) =ᵐ[locationLaw η θ] -ℓ := by
    have hsub := (measurePreserving_sub_right volume θ).quasiMeasurePreserving
    filter_upwards [hT.quasiMeasurePreserving.ae_eq_comp hℓ, hℓ,
      (locationLaw_absolutelyContinuous η θ).ae_le (hsub.ae hsymm),
      (locationLaw_absolutelyContinuous η θ).ae_le (hsub.ae hodd)] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.neg_apply, h₂, Function.comp_apply, hθ, h₃, h₄, neg_div]
  -- The nuisance scores are invariant under it.
  have hNT (u) (hu : u ∈ N) : u ∘ (2 * θ - ·) =ᵐ[locationLaw η θ] u := by
    obtain ⟨g, hg, hug⟩ := hN u hu
    filter_upwards [hT.quasiMeasurePreserving.ae_eq_comp hug, hug] with x h₁ h₂
    rw [h₁, h₂, Function.comp_apply, hθ, hg]
  have heff := efficientScore_eq_self_of_measurePreserving hT hNT hℓT
  refine ⟨heff, Matrix.ext fun i j ↦ ?_⟩
  rw [efficientInformationMatrix_apply, heff, L2.inner_def, Matrix.of_apply,
    ← hm.integral_sq_locationScore hη η' θ]
  refine integral_congr_ae (hℓ.mono fun x hx ↦ ?_)
  simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

end TauCeti
