/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Jacobian
public import TauCeti.MeasureTheory.Function.MemLpLoc
import scripts.DocRoles

set_option doc.verso true

/-!
# Local $`L^p` classes under $`C^1` changes of variables

Let $`E` be a finite-dimensional real normed space with an additive Haar measure $`\mu`, and let
$`\Phi` be $`C^1` on an open set $`\Omega \subseteq E`, with invertible derivative at every point of
a set $`U \subseteq \Omega` and mapping $`U` into $`V`. Precomposition with $`\Phi` maps the local
$`L^p` class of $`V` into that of $`U` ({forward}`TauCeti.MemLpLoc.comp_contDiffOn_diffeo`). The
same holds for the transformed derivative field $`x \mapsto D(\Phi(x)) \circ D\Phi(x)` of a locally
$`L^p` operator field $`D` ({forward}`TauCeti.MemLpLoc.comp_fderiv_contDiffOn_diffeo`). These are
the two $`L^p` conditions in the change of variables for local Sobolev classes, where $`D` is a weak
derivative of $`u`.

No bound on $`D\Phi` or on its inverse is assumed, and $`\Phi` need not be injective. On each
compact subset of $`U` the derivative is bounded and the Jacobian is bounded below, and $`\Phi` is
injective near each point by the inverse function theorem
({name}`MeasureTheory.MemLp.comp_restrict_of_isCompact`). So $`x \mapsto e^x` from $`\mathbb{R}` to
$`(0, \infty)`, whose derivative is unbounded, and the covering $`z \mapsto z^2` of
$`\mathbb{C} \setminus \{0\}`, which identifies $`z` and $`-z`, are both admissible. The sets $`U`
and $`V` need not be open: compact subsets of $`U` may reach its boundary, as for half-discs in the
plane.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] {p : ℝ≥0∞} {Φ : E → E} {Ω U V : Set E}

/-- *Change of variables in local $`L^p` classes.* If {lean}`Φ` is $`C^1` on an open set
$`\Omega \supseteq U`, with invertible derivative on {lean}`U`, and maps {lean}`U` into {lean}`V`,
then precomposition with {lean}`Φ` maps $`L^p_{\mathrm{loc}}(V)` into $`L^p_{\mathrm{loc}}(U)`.
Neither injectivity of {lean}`Φ` nor a bound on its derivative or on the inverse of its derivative
is needed. -/
theorem MemLpLoc.comp_contDiffOn_diffeo {u : E → F} (hu : MemLpLoc p V u μ) (hΩ : IsOpen Ω)
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hdet : ∀ x ∈ U, (fderiv ℝ Φ x).det ≠ 0) (hUΩ : U ⊆ Ω)
    (hmaps : MapsTo Φ U V) : MemLpLoc p U (fun x => u (Φ x)) μ :=
  memLpLoc_iff.2 fun _ hKU hK => MemLp.comp_restrict_of_isCompact
    (memLpLoc_iff.1 hu _ ((image_mono hKU).trans hmaps.image_subset)
      (hK.image_of_continuousOn (hΦ.continuousOn.mono (hKU.trans hUΩ))))
    hΩ hΦ (fun x hx => hdet x (hKU hx)) hK (hKU.trans hUΩ)

/-- The transformed derivative $`x \mapsto D(\Phi(x)) \circ D\Phi(x)` of a locally $`L^p` operator
field {lean}`D` is locally $`L^p`, under the hypotheses of
{name}`TauCeti.MemLpLoc.comp_contDiffOn_diffeo`. -/
theorem MemLpLoc.comp_fderiv_contDiffOn_diffeo [NormedSpace ℝ F] {D : E → E →L[ℝ] F}
    (hD : MemLpLoc p V D μ) (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 1 Φ Ω)
    (hdet : ∀ x ∈ U, (fderiv ℝ Φ x).det ≠ 0) (hUΩ : U ⊆ Ω) (hmaps : MapsTo Φ U V) :
    MemLpLoc p U (fun x => (D (Φ x)).comp (fderiv ℝ Φ x)) μ :=
  memLpLoc_iff.2 fun _ hKU hK => MemLp.comp_fderiv_restrict_of_isCompact
    (memLpLoc_iff.1 hD _ ((image_mono hKU).trans hmaps.image_subset)
      (hK.image_of_continuousOn (hΦ.continuousOn.mono (hKU.trans hUΩ))))
    hΩ hΦ (fun x hx => hdet x (hKU hx)) hK (hKU.trans hUΩ)

end TauCeti
