/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.GroupTheory.Amenable.Basic
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals of translation orbits in {forward_lean (ns := TauCeti.Mean.IsLeftInvariant)}`UCB` and
invariant means

Let $`\mu` be a measure on a topological group $`G` and $`h` an integrable real function on $`G`.
For $`f` in {name}`TauCeti.UCB` of $`G` the orbit map $`y \mapsto L_y f`, with
$`(L_y(f))(x) = f(y^{-1} \cdot x)`, is continuous for the supremum norm, so the {name}`TauCeti.UCB`
of $`G`-valued Bochner integral

$$`\int h(y) \cdot L_y f \, d\mu(y) \in \operatorname{UCB}(G)`

is defined. It is the function $`x \mapsto \int h(y) \cdot f(y^{-1} \cdot x) \, d\mu(y)`, the
convolution of $`h` with $`f`, and its supremum norm is at most
$`\left(\int \|h\|\right) \cdot \|f\|`; it is nonnegative when $`h` and $`f` are. Since a mean is a
continuous linear functional, it commutes with the integral:
$`m\left(\int h(y) \cdot L_y f \, d\mu(y)\right) = \int h(y) \cdot m(L_y f) \, d\mu(y)`. For a
left-invariant mean the integrand is $`h(y) \cdot m(f)`, so

$$`m\left(\int h(y) \cdot L_y f \, d\mu(y)\right) = \left(\int h(y) \, d\mu(y)\right) \cdot m(f).`

In particular a left-invariant mean does not see convolution of a function in {name}`TauCeti.UCB` of
$`G` with a kernel of integral one. This is the identity $`m(h \star \psi) = m(\psi)` used to extend
an invariant mean on {name}`TauCeti.UCB` of $`G` to an invariant mean on $`L^\infty` of a Haar
measure, by smoothing $`L^\infty` functions into {name}`TauCeti.UCB` of $`G`.

No σ-finiteness of $`\mu` and no second countability of $`G` is assumed. The measure is only asked
to be inner regular for compact sets on sets of finite measure, as every regular measure is; for
instance a Haar measure of a locally compact group, which need not be σ-finite. An integrable $`h`
lives on a σ-finite set, which up to a null set is a countable union of compact sets, and the orbit
map has separable image on each of them
({name}`MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable_smul`).

## Main results

* {forward}`TauCeti.UCB.integrable_smul_leftTranslation`: the orbit integrand
  $`y \mapsto h y \cdot L_y f` is integrable.
* {forward}`TauCeti.UCB.integral_smul_leftTranslation_apply`: the orbit integral is the convolution
  $`x \mapsto \int h(y) \cdot f(y^{-1} \cdot x) \, d\mu(y)`.
* {forward}`TauCeti.UCB.norm_integral_smul_leftTranslation_le`: its norm is at most
  $`\left(\int \|h\|\right) \cdot \|f\|`.
* {forward}`TauCeti.UCB.integral_smul_leftTranslation_nonneg`: it is nonnegative when $`h` and $`f`
  are.
* {forward}`TauCeti.Mean.apply_integral_smul_leftTranslation`: a mean commutes with the orbit
  integral.
* {forward}`TauCeti.Mean.IsLeftInvariant.apply_integral_smul_leftTranslation`: a left-invariant mean
  takes the value $`\left(\int h\right) \cdot m(f)` at the orbit integral.

## References

* B. Bekka, P. de la Harpe, A. Valette, _Kazhdan's Property (T)_, Appendix G, proof of
  Theorem G.3.1.
-/

public section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  {μ : Measure G} {h : G → ℝ}

namespace UCB

/-- The norm of the orbit integral $`\int h(y) \cdot L_y f \, d\mu(y)` is at most
$`\left(\int \|h\|\right) \cdot \|f\|`, for every function {lean}`h` and every measure {lean}`μ`. -/
theorem norm_integral_smul_leftTranslation_le (f : UCB G) :
    ‖∫ y, h y • leftTranslation y f ∂μ‖ ≤ (∫ y, ‖h y‖ ∂μ) * ‖f‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_smul, LinearIsometryEquiv.norm_map, integral_mul_const]

variable [BorelSpace G] [μ.InnerRegularCompactLTTop]

/-- For an integrable {lean}`h`, the orbit integrand $`y \mapsto h y \cdot L_y f` is integrable in
{lean}`UCB G`. -/
theorem integrable_smul_leftTranslation (hh : Integrable h μ) (f : UCB G) :
    Integrable (fun y => h y • leftTranslation y f) μ :=
  hh.smul_bdd_of_continuous ‖f‖ (continuous_leftTranslation_apply f) (.of_forall fun _ =>
    (LinearIsometryEquiv.norm_map _ _).le)

end UCB

namespace Mean

variable [BorelSpace G] [μ.InnerRegularCompactLTTop]

/-- A mean commutes with the orbit integral:
$`m\left(\int h(y) \cdot L_y f \, d\mu(y)\right) = \int h(y) \cdot m(L_y f) \, d\mu(y)`.
-/
theorem apply_integral_smul_leftTranslation (m : Mean G) (hh : Integrable h μ) (f : UCB G) :
    m (∫ y, h y • UCB.leftTranslation y f ∂μ) = ∫ y, h y * m (UCB.leftTranslation y f) ∂μ := by
  rw [← coe_toContinuousLinearMap,
    ← ContinuousLinearMap.integral_comp_comm _ (UCB.integrable_smul_leftTranslation hh f)]
  simp only [map_smul, smul_eq_mul]

/-- A left-invariant mean takes the value $`\left(\int h\right) \cdot m(f)` at the orbit integral
$`\int h(y) \cdot L_y f \, d\mu(y)`. In particular it takes the value {lean}`m f` when {lean}`h` has
integral one. -/
theorem IsLeftInvariant.apply_integral_smul_leftTranslation {m : Mean G} (hm : m.IsLeftInvariant)
    (hh : Integrable h μ) (f : UCB G) :
    m (∫ y, h y • UCB.leftTranslation y f ∂μ) = (∫ y, h y ∂μ) * m f := by
  simp only [m.apply_integral_smul_leftTranslation hh, hm.apply_leftTranslation,
    integral_mul_const]

end Mean

namespace UCB

variable [BorelSpace G] [μ.InnerRegularCompactLTTop]

/-- The orbit integral $`\int h(y) \cdot L_y f \, d\mu(y)` is the convolution
$`x \mapsto \int h(y) \cdot f(y^{-1} \cdot x) \, d\mu(y)`, evaluated at every point. -/
theorem integral_smul_leftTranslation_apply (hh : Integrable h μ) (f : UCB G) (x : G) :
    ((∫ y, h y • leftTranslation y f ∂μ : UCB G) : G →ᵇ ℝ) x =
      ∫ y, h y * (f : G →ᵇ ℝ) (y⁻¹ * x) ∂μ := by
  simpa only [Mean.eval_apply, leftTranslation_apply] using
    (Mean.eval G x).apply_integral_smul_leftTranslation hh f

/-- The orbit integral $`\int h(y) \cdot L_y f \, d\mu(y)` is nonnegative when {lean}`h` is almost
everywhere nonnegative and {lean}`f` is nonnegative. -/
theorem integral_smul_leftTranslation_nonneg (hh : Integrable h μ) (hh₀ : 0 ≤ᵐ[μ] h) {f : UCB G}
    (hf : 0 ≤ f) : 0 ≤ ∫ y, h y • leftTranslation y f ∂μ := by
  refine le_def.2 fun x => ?_
  rw [integral_smul_leftTranslation_apply hh, ZeroMemClass.coe_zero,
    FunLike.coe_zero, Pi.zero_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hh₀] with y hy
  exact mul_nonneg hy (le_def.1 hf _)

end UCB

end TauCeti
