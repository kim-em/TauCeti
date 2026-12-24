/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TwistMap.OpenStrip.Basic
public import TauCeti.Geometry.Symplectic.Annulus.TwistBand
import scripts.DocRoles

set_option doc.verso true

/-!
# The generating function of an exact monotone twist map

Let $`F` be a monotone twist map of the open strip $`\mathbb{R} \times J`
({name}`TauCeti.IsMonotoneTwistMap`) and $`Q(x, y) = (x, F_1(x, y))` its twist coordinates
({name}`TauCeti.stripTwistCoord`), which record the first coordinates of the two ends of the step
$`(x, y) \mapsto F(x, y)`. Since $`y \mapsto F_1(x, y)` is strictly increasing with
$`\partial_y F_1 > 0`, $`Q` is injective on the strip
({forward}`TauCeti.IsMonotoneTwistMap.injOn_stripTwistCoord`) and a local diffeomorphism there, so
its image $`D` is open ({forward}`TauCeti.IsMonotoneTwistMap.isOpen_image_stripTwistCoord`).

If $`F` is exact for the primitive $`\lambda = g \, dx` with primitive $`S`, that is
$`dS_p = g(F(p)) \, (dF_p)_1 - g(p) \, dx` on the strip, then
$`h = S \circ Q^{-1} : D \to \mathbb{R}`, the band generating function
{forward_lean}`TauCeti.stripBandGeneratingFunction F J S`, is a generating function of $`F`
({forward}`TauCeti.IsMonotoneTwistMap.hasFDerivAt_stripBandGeneratingFunction`):

$`dh_{Q(p)} = g(F(p)) \, dX - g(p) \, dx`, that is $`g(x, y) = -\partial_1 h(x, F_1(x, y))` and
$`g(F(x, y)) = \partial_2 h(x, F_1(x, y))`,

with $`h \circ Q = S` on the strip ({name}`TauCeti.stripBandGeneratingFunction_stripTwistCoord`),
and $`h` is invariant under the diagonal deck translation
$`(x, X) \mapsto (x + \mathcal{l}, X + \mathcal{l})` when $`S` is $`\mathcal{l}`-periodic
({forward}`TauCeti.IsMonotoneTwistMap.periodic_stripBandGeneratingFunction`).

## References

* M. R. Herman, _Sur les courbes invariantes par les difféomorphismes de l'anneau, Vol. 1_,
  Astérisque 103–104, 1983, Chapitre I, §4.3.
-/

public section

noncomputable section

open Set Filter Topology Function

namespace TauCeti

namespace IsMonotoneTwistMap

variable {ℓ : ℝ} {J : Set ℝ} {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

/-- *The twist coordinates are injective on the strip*, by the twist condition. -/
theorem injOn_stripTwistCoord (hF : IsMonotoneTwistMap ℓ J F) :
    InjOn (stripTwistCoord F) (Prod.snd ⁻¹' J) :=
  TauCeti.injOn_stripTwistCoord hF.ordConnected fun q hq =>
    (hF.fderiv_fst_pos q ⟨mem_univ _, hq⟩).ne'

/-- *The image $`D` of the strip under the twist coordinates is open.* -/
theorem isOpen_image_stripTwistCoord (hF : IsMonotoneTwistMap ℓ J F) :
    IsOpen (stripTwistCoord F '' (Prod.snd ⁻¹' J)) :=
  TauCeti.isOpen_image_stripTwistCoord le_rfl hF.isOpen
    (fun _ hq => hF.contDiffOn.contDiffAt (hF.isOpen_strip.mem_nhds ⟨mem_univ _, hq⟩))
    fun q hq => (hF.fderiv_fst_pos q ⟨mem_univ _, hq⟩).ne'

/-- *The generating function of an exact monotone twist map.* If {lean}`S` satisfies
$`dS_p = g(F(p)) \, (dF_p)_1 - g(p) \, dx` at a point {lean}`p` of the strip, as a primitive of
$`F^*\lambda - \lambda` for $`\lambda = g \, dx` does everywhere on the strip, then
$`h = S \circ Q^{-1}` has derivative $`g(F(p)) \, dX - g(p) \, dx` at $`Q(p) = (x, F_1(x, y))`:
$`\partial_1 h(x, F_1(x, y)) = -g(x, y)` and $`\partial_2 h(x, F_1(x, y)) = g(F(x, y))`. -/
theorem hasFDerivAt_stripBandGeneratingFunction (hF : IsMonotoneTwistMap ℓ J F)
    {g S : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ J)
    (hS : HasFDerivAt S (g (F p) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (fderiv ℝ F p) - g p • ContinuousLinearMap.fst ℝ ℝ ℝ) p) :
    HasFDerivAt (stripBandGeneratingFunction F J S)
      (g (F p) • ContinuousLinearMap.snd ℝ ℝ ℝ - g p • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (stripTwistCoord F p) :=
  hasFDerivAt_of_eventuallyEq_comp_stripTwistCoord
    (hF.contDiffOn.contDiffAt (hF.isOpen_strip.mem_nhds hp)) one_ne_zero
    (hF.fderiv_fst_pos p hp).ne' hS <|
    eventually_of_mem (hF.isOpen_strip.mem_nhds hp) fun _ hq =>
      stripBandGeneratingFunction_stripTwistCoord hF.injOn_stripTwistCoord hq.2

/-- *The generating function is invariant under the diagonal deck translation*
$`(x, X) \mapsto (x + \mathcal{l}, X + \mathcal{l})` when the primitive {lean}`S` is
{lean}`ℓ`-periodic in {lean}`x`. -/
theorem periodic_stripBandGeneratingFunction (hF : IsMonotoneTwistMap ℓ J F) {S : ℝ × ℝ → ℝ}
    (hper : ∀ x, ∀ y ∈ J, S (x + ℓ, y) = S (x, y)) :
    Periodic (stripBandGeneratingFunction F J S) (ℓ, ℓ) :=
  TauCeti.periodic_stripBandGeneratingFunction hF.injOn_stripTwistCoord
    (fun ⟨x, y⟩ hy => by simpa using congrArg Prod.fst (hF.apply_add_period x y hy))
    fun ⟨x, y⟩ hy => by simpa using hper x y hy

end IsMonotoneTwistMap

end TauCeti
