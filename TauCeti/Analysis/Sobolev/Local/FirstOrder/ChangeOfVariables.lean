/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.MemLpLoc.ChangeOfVariables
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of variables in first-order local Sobolev classes

Let $`E` be a finite-dimensional real normed space carrying an additive Haar measure $`\mu`, and let
$`\Phi : E \to E` be $`C^1` on an open set $`\Omega'`, with invertible derivative at every point of
$`\Omega'`, mapping $`\Omega'` into an open set $`\Omega`. Precomposition with $`\Phi` maps the
first-order local Sobolev class $`W^{1,p}_{\mathrm{loc}}(\Omega; F)` into
$`W^{1,p}_{\mathrm{loc}}(\Omega'; F)`, for every exponent $`p` and every complete real normed
codomain $`F` ({forward}`TauCeti.MemW1pLoc.comp_contDiffOn_diffeo`). If $`Du` is a weak derivative
of $`u` on $`\Omega`, then $`x \mapsto Du(\Phi(x)) \circ D\Phi(x)` is a weak derivative of
$`u \circ \Phi` on $`\Omega'` ({name}`TauCeti.HasWeakFDerivOn.comp_contDiffOn_diffeo`), and by
uniqueness of weak derivatives ({name}`TauCeti.HasWeakFDerivOn.ae_eq`) every weak derivative of
$`u \circ \Phi` on $`\Omega'` agrees with it almost everywhere.

No bound on $`D\Phi` or on its inverse is assumed, $`\Phi` need not be injective, and $`E` carries
no inner product. Each ingredient is local: on a compact subset of $`\Omega'` the derivative of
$`\Phi` is bounded, its Jacobian is bounded below, and $`\Phi` is injective near each point by the
inverse function theorem. The local $`L^p` conditions on $`u \circ \Phi` and on the transformed
derivative are {name}`TauCeti.MemLpLoc.comp_contDiffOn_diffeo` and
{name}`TauCeti.MemLpLoc.comp_fderiv_contDiffOn_diffeo`. Along the same maps, null sets and
almost-everywhere strong measurability pull back, since an invertible derivative is surjective
({name (scope := "TauCeti.MeasureTheory.Measure.Haar.Submersion")}`ContDiffOn.addHaar_preimage_inter_eq_zero_of_surjective_fderiv`,
{name (scope := "TauCeti.MeasureTheory.Measure.Haar.Submersion")}`MeasureTheory.AEStronglyMeasurable.comp_contDiffOn_of_surjective_fderiv`).

Two examples show that neither bound nor injectivity is needed: the exponential map carries
$`\mathbb{R}` into $`(0, \infty)` with unbounded derivative ({forward}`TauCeti.MemW1pLoc.comp_exp`),
and $`z \mapsto z^2` is a two-sheeted covering of $`\mathbb{C} \setminus \{0\}` by itself
({forward}`TauCeti.MemW1pLoc.comp_sq`).

## References

* W. P. Ziemer, _Weakly Differentiable Functions_, Graduate Texts in Mathematics 120, Springer,
  1989, Theorem 2.2.2 (bi-Lipschitz changes of variables).
* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Proposition 9.6.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}

/-- *Change of variables in $`W^{1,p}_{\mathrm{loc}}`.* If {lean}`Φ` is $`C^1` on an open set
{lean}`Ω'`, with invertible derivative there, and maps {lean}`Ω'` into an open set {lean}`Ω`, then
precomposition with {lean}`Φ` maps {name}`MemW1pLoc` with exponent {lean}`p` on {lean}`Ω` into
{name}`MemW1pLoc` with exponent {lean}`p` on {lean}`Ω'`. The map {lean}`Φ` need not be injective,
and neither its derivative nor the inverse of its derivative need be bounded on {lean}`Ω'`. -/
theorem MemW1pLoc.comp_contDiffOn_diffeo {Ω Ω' : Opens E} {u : E → F} {Φ : E → E}
    (hu : MemW1pLoc p Ω u μ) (hΦ : ContDiffOn ℝ 1 Φ Ω')
    (hdet : ∀ x ∈ (Ω' : Set E), (fderiv ℝ Φ x).det ≠ 0) (hmaps : MapsTo Φ Ω' Ω) :
    MemW1pLoc p Ω' (fun x => u (Φ x)) μ := by
  obtain ⟨huLp, Du, hDu, hDuLp⟩ := memW1pLoc_iff.1 hu
  exact memW1pLoc_iff.2 ⟨huLp.comp_contDiffOn_diffeo Ω'.isOpen hΦ hdet subset_rfl hmaps, _,
    hDu.comp_contDiffOn_diffeo hΦ hdet hmaps,
    hDuLp.comp_fderiv_contDiffOn_diffeo Ω'.isOpen hΦ hdet subset_rfl hmaps⟩

/-- *A change of variables with unbounded derivative.* The exponential map carries $`\mathbb{R}`
into $`(0, \infty)`, so precomposition with it maps $`W^{1,p}_{\mathrm{loc}}((0, \infty); F)` into
$`W^{1,p}_{\mathrm{loc}}(\mathbb{R}; F)`, although its derivative $`e^x` is unbounded on
$`\mathbb{R}`. -/
theorem MemW1pLoc.comp_exp {u : ℝ → F} (hu : MemW1pLoc p ⟨Ioi 0, isOpen_Ioi⟩ u) :
    MemW1pLoc p ⊤ (fun x => u (Real.exp x)) := by
  refine hu.comp_contDiffOn_diffeo Real.contDiff_exp.contDiffOn (fun x _ => ?_)
    fun x _ => Real.exp_pos x
  rw [(Real.hasDerivAt_exp x).hasFDerivAt.fderiv, ContinuousLinearMap.det_toSpanSingleton]
  exact (Real.exp_pos x).ne'

/-- *A non-injective change of variables.* The map $`z \mapsto z^2` of $`\mathbb{C} \setminus \{0\}`
to itself identifies $`z` and $`-z`, and its real derivative has Jacobian $`4 \|z\|^2 \ne 0`;
precomposition with it preserves $`W^{1,p}_{\mathrm{loc}}(\mathbb{C} \setminus \{0\}; F)`. -/
theorem MemW1pLoc.comp_sq {u : ℂ → F} (hu : MemW1pLoc p ⟨{0}ᶜ, isOpen_compl_singleton⟩ u) :
    MemW1pLoc p ⟨{0}ᶜ, isOpen_compl_singleton⟩ (fun z => u (z ^ 2)) := by
  refine hu.comp_contDiffOn_diffeo (contDiff_id.pow 2).contDiffOn (fun z hz => ?_)
    fun z hz => pow_ne_zero 2 hz
  rw [(differentiableAt_pow 2).det_complexToReal_fderiv, deriv_pow_field]
  simpa using hz

end TauCeti
