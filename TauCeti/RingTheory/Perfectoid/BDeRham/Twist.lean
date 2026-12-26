/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Thickening
public import TauCeti.RingTheory.RingHom.SquareZero
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting multiplication by $`\mu` on the second Fontaine thickening

For a $`p`-adically complete commutative ring $`S` in which $`p` is not a unit, the projection the
ring homomorphism $`\operatorname{fontaineThickeningProj}(S, p, 2)` (built from the proof that
$`2 \neq 0`) from $`\operatorname{fontaineThickening}(S, p, 2)` to $`S[1/p]` has square-zero kernel
(making $`\operatorname{fontaineThickening}(S, p, 2)` a square-zero thickening of $`S[1/p]` whenever
$`\theta_S[1/p]` is surjective). Given a ring homomorphism $`f \colon R \to S`, a ring automorphism
$`g \colon R \simeq_{+*} R`, and $`\mu, \chi \in W(R^\flat)` with $`\theta_R(\mu) = 0` and
$`g^{-1}(\mu) - \chi \cdot \mu \in (\mu^2)` (as holds for $`\mu = [\varepsilon] - 1` and the
cyclotomic character $`\chi(g^{-1})` in $`A_{\inf}`), the relation $`\mu^2 = 0` in
$`\operatorname{fontaineThickening}(S, p, 2)` implies that the image of $`\mu` along $`f` equals the
image of $`\chi` times the image of $`\mu` along $`f \circ g`, and hence that
{name}`RingHom.squareZeroMul` for $`\mu` along $`f` equals {name}`RingHom.squareZeroMul` for $`\mu`
along $`f \circ g` scaled by the image
$`\operatorname{algebraMap}(S, \_, f(g(\operatorname{fontaineTheta}(R, p, \chi))))` of $`\chi` along
$`f \circ g` in $`S[1/p]`.

## Main results

* {forward}`TauCeti.algebraMap_fontaineThickening_eq_mul_twist`: if
  $`g^{-1}(\mu) - \chi \cdot \mu \in (\mu^2)` in $`W(R^\flat)` with $`\theta_R(\mu) = 0`, then the
  image of $`\mu` in $`\operatorname{fontaineThickening}(S, p, 2)` along $`f`, a ring homomorphism
  from $`R` to $`S` equals the image of $`\chi` times the image of $`\mu` along the twisted map
  $`f \circ g`.
* {forward}`TauCeti.squareZeroMul_fontaineThickeningProj_twist`: {name}`RingHom.squareZeroMul` on
  $`\operatorname{fontaineThickeningProj}(S, p, 2)` for the image of $`\mu` along $`f` at $`t`
  equals {name}`RingHom.squareZeroMul` for the image of $`\mu` along $`f \circ g` at
  $`c_{\chi} \cdot t`, where
  $`c_{\chi} = \operatorname{algebraMap}(S, \_, f(g(\operatorname{fontaineTheta}(R, p, \chi))))` is
  the image of $`\chi` along $`f \circ g` in $`S[1/p]`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file
[src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean)
(the source's twist lemma for multiplication by $`\mu` on thickenings).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Ideal WittVector

namespace TauCeti

section Twist

variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]

/-- If $`g^{-1}(\mu) - \chi \cdot \mu \in (\mu^2)` in $`W(R^\flat)` with $`\theta_R(\mu) = 0`, then
in {lean}`fontaineThickening S p 2` the image of {lean}`μ` along {lean}`f : R →+* S` equals the
image of {lean}`χ` times the image of {lean}`μ` along the twisted homomorphism $`f \circ g`. -/
theorem algebraMap_fontaineThickening_eq_mul_twist (g : R ≃+* R) (f : R →+* S)
    (μ χ : WittVector p (PreTilt R p)) (hμ : fontaineTheta R p μ = 0)
    (h_twist : ∃ a : WittVector p (PreTilt R p),
      WittVector.map (PreTilt.map p (g.symm : R →+* R)) μ - χ * μ = μ ^ 2 * a) :
    algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
        (WittVector.map (PreTilt.map p f) μ) =
      algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
          (WittVector.map (PreTilt.map p (f.comp (g : R →+* R))) χ) *
        algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
          (WittVector.map (PreTilt.map p (f.comp (g : R →+* R))) μ) := by
  obtain ⟨a, ha⟩ := h_twist
  have hμ_eq : μ = WittVector.map (PreTilt.map p (g : R →+* R)) (χ * μ + μ ^ 2 * a) := by
    have h1 : WittVector.map (PreTilt.map p (g : R →+* R))
        (WittVector.map (PreTilt.map p (g.symm : R →+* R)) μ) = μ := by
      rw [← RingHom.comp_apply, ← WittVector.map_comp, ← PreTilt.map_comp,
        RingEquiv.comp_symm, PreTilt.map_id, WittVector.map_id, RingHom.id_apply]
    exact h1.symm.trans (congrArg _ (eq_add_of_sub_eq' ha))
  have hker : fontaineThickeningProj S p 2 two_ne_zero
      (algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
        (WittVector.map (PreTilt.map p (f.comp (g : R →+* R))) μ)) = 0 := by
    simp [WittVector.theta_natural, hμ]
  have hsq : algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
      (WittVector.map (PreTilt.map p (f.comp (g : R →+* R))) μ) ^ 2 = 0 := by
    rw [pow_two]
    exact mul_eq_zero_of_mem_ker_fontaineThickeningProj S p hker hker
  conv_lhs =>
    rw [hμ_eq, ← RingHom.comp_apply (WittVector.map (PreTilt.map p f)), ← WittVector.map_comp,
      ← PreTilt.map_comp]
  simp only [map_add, map_mul, map_pow, hsq, zero_mul, add_zero]

/-- *Twist formula for multiplication by {lean}`μ` on the second Fontaine thickening.* If
{lean}`g : R ≃+* R` and $`\mu, \chi \in W(R^\flat)` satisfy $`\theta_R(\mu) = 0` and
$`g^{-1}(\mu) - \chi \cdot \mu \in (\mu^2)`, then for any {lean}`f : R →+* S` with surjective
$`\theta_S[1/p]`, {name}`RingHom.squareZeroMul` for the image of {lean}`μ` along {lean}`f` equals
{name}`RingHom.squareZeroMul` for the image of {lean}`μ` along $`f \circ g` precomposed with
multiplication by the image
$`\operatorname{algebraMap}(S, \_, f(g(\operatorname{fontaineTheta}(R, p, \chi))))` of {lean}`χ`
along $`f \circ g` in $`S[1/p]`. -/
theorem squareZeroMul_fontaineThickeningProj_twist
    (hsurj : Function.Surjective (fontaineThetaInvertP S p))
    (g : R ≃+* R) (f : R →+* S) (μ χ : WittVector p (PreTilt R p)) (hμ : fontaineTheta R p μ = 0)
    (h_twist : ∃ a : WittVector p (PreTilt R p),
      WittVector.map (PreTilt.map p (g.symm : R →+* R)) μ - χ * μ = μ ^ 2 * a)
    (t : Localization.Away (p : S)) :
    (fontaineThickeningProj S p 2 two_ne_zero).squareZeroMul
        (fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj)
        (ker_fontaineThickeningProj_pow_eq_bot S p 2 two_ne_zero)
        (algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
          (WittVector.map (PreTilt.map p f) μ))
        (by simp [WittVector.theta_natural, hμ]) t =
      (fontaineThickeningProj S p 2 two_ne_zero).squareZeroMul
        (fontaineThickeningProj_surjective S p 2 two_ne_zero hsurj)
        (ker_fontaineThickeningProj_pow_eq_bot S p 2 two_ne_zero)
        (algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
          (WittVector.map (PreTilt.map p (f.comp (g : R →+* R))) μ))
        (by simp [WittVector.theta_natural, hμ])
        (algebraMap S (Localization.Away (p : S)) (f (g (fontaineTheta R p χ))) * t) := by
  have hproj : fontaineThickeningProj S p 2 two_ne_zero
      (algebraMap (WittVector p (PreTilt S p)) (fontaineThickening S p 2)
        (WittVector.map (PreTilt.map p (f.comp (g : R →+* R))) χ)) =
      algebraMap S (Localization.Away (p : S)) (f (g (fontaineTheta R p χ))) := by
    simp [WittVector.theta_natural]
  rw [← hproj]
  exact RingHom.squareZeroMul_eq_of_eq_mul _ _ _ _ _
    (algebraMap_fontaineThickening_eq_mul_twist p g f μ χ hμ h_twist) t

end Twist

end TauCeti
