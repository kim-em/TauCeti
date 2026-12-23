/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.L2
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.FractionalPower
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
import TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.Spectrum
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Commute
import TauCeti.Geometry.Manifold.ContMDiffMap.L2
import TauCeti.Geometry.Manifold.Sobolev.ComplexInterpolation
import scripts.DocRoles

set_option doc.verso true

/-!
# Sobolev domains of the powers of an elliptic operator on a compact manifold

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a finite measure on $`M` with a
smooth positive density, and $`P` an elliptic classical pseudodifferential operator of order
$`m \ge 0` whose realization $`A` in $`L^2(M, \mu)`, with domain $`H^m(M)`
({name}`TauCeti.chartSobolevRealization`), is self-adjoint with compact resolvent. This holds when
$`n \ne 0`, $`P` is formally self-adjoint and $`m > 0`
({name}`TauCeti.IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization`,
{name}`TauCeti.IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization`). If $`A` is
moreover strictly positive, $`0 \le \operatorname{re} \langle A u, u \rangle` with $`\ker A = 0`, it
has spectral powers $`A^{-s} = G^s`, where $`G = A^{-1}` is its Green operator
({name}`LinearPMap.negPow`), and $`A^s`, the inverse of $`A^{-s}` on its range
({name}`LinearPMap.posPow`). A typical example is $`1 + \Delta` for the nonnegative Laplacian
$`\Delta` of a Riemannian metric, with $`m = 2`.

For every natural number $`k` and smooth function $`u`, $`A^k u` is the class of $`P^k u`
({forward}`TauCeti.posPow_natCast_chartSobolevRealization_toLp`). For instance, on the circle with
$`A = 1 - \partial^2`, $`\operatorname{dom}(A)^k = H^{2 k}`, and $`\|A^k u\|`, the $`\mathcal{l}^2`
norm of the Fourier coefficients $`(1 + j^2)^k \hat{u}(j)`, is equivalent to the norm of $`H^{2 k}`.

The Green operator gains exactly $`m` orders, even if the kernel is nontrivial. For $`t \ge 0`,
$`G f \in H^{t + m}(M)` if and only if $`f \in H^t(M)`. This follows from elliptic regularity
applied to $`A G f = f - \Pi f`, since the projection $`\Pi f` onto the kernel is smooth. Iterating
gives $`G^k f \in H^{t + k m}(M)` if and only if $`f \in H^t(M)`
({forward}`TauCeti.IsClassicalElliptic.greenOperator_pow_chartSobolevRealization_mem_range_iff`).

For $`\ker A = 0`, the range of $`G^k` is all of $`H^{k m}(M)`
({forward}`TauCeti.IsClassicalElliptic.range_greenOperator_pow_chartSobolevRealization`).
Regularity gives one inclusion at $`t = 0`. For the reverse inclusion, $`G^k` inverts the
realization of $`P^k` on its domain $`H^{k m}(M)`, by induction using
{name}`TauCeti.chartSobolevRealization_comp_apply`. Positivity then identifies $`G^k` with $`A^{-k}`
and the realization of $`P^k` with $`A^k`
({forward}`TauCeti.IsClassicalElliptic.posPow_natCast_eq_chartSobolevRealization_pow`).

For every real $`s \ge 0`, including every natural number $`k`, the Sobolev domain is

$`\operatorname{dom}(A^s) = H^{s m}(M)`

({forward}`TauCeti.IsClassicalElliptic.domain_posPow_chartSobolevRealization`), and $`A^{-s}` is an
isomorphism of $`L^2(M, \mu)` onto $`H^{s m}(M)`
({forward}`TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow`), so
the norm of $`H^{s m}(M)` is equivalent to $`\|A^s x\|`
({forward}`TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_posPow`). More generally
$`A^{-\sigma}` is an isomorphism of $`H^{\tau m}(M)` onto $`H^{(\sigma + \tau) m}(M)` for all real
$`\sigma, \tau \ge 0` (in the namespace TauCeti,
{forward (full := TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp)}`IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp`),
so $`A^{-\sigma}` gains exactly $`\sigma m` orders
({forward}`TauCeti.IsClassicalElliptic.negPow_chartSobolevRealization_mem_range_iff`). For
$`0 \le \theta \le 1` this is complex interpolation: the domain of $`A^{\theta}` is the
interpolation space $`[L^2(M, \mu), \operatorname{dom}(A)]_{\theta}`
({name}`LinearPMap.domainCoupleComplexMethodEquiv`), the isomorphisms $`H^0(M) \simeq L^2(M, \mu)`
and $`A^{-1} : L^2(M, \mu) \simeq H^m(M)` identify the couple
$`(L^2(M, \mu), \operatorname{dom}(A))` with $`(H^0(M), H^m(M))`
({name}`LinearPMap.exists_continuousLinearEquiv_complexMethodSpace_eq_negPow`), and
$`[H^0(M), H^m(M)]_{\theta} = H^{\theta m}(M)` ({name}`TauCeti.chartSobolevComplexMethodEquiv`). A
general $`s` is $`k + \theta` with $`k = \lfloor s\rfloor`, and $`A^{-s} = G^k A^{-\theta}`, where
$`G^k` gains exactly $`k m` orders ({name}`LinearPMap.range_negPow_eq_of_le_one`). For instance, on
the circle with $`A = 1 - \partial^2`, $`\operatorname{dom}(A)^{1/2} = H^1`.

The two domain bounds need different hypotheses. For a nonnegative elliptic realization,
$`\operatorname{ran}(G^s) \subseteq H^{j m}(M)` for every natural $`j \le s`. Here
$`\operatorname{ran}(G^s)` is the reduced domain used by {name}`LinearPMap.posPow`. For $`s > 0`
this excludes nonzero kernel vectors, which belong to the full spectral-power domain. With
injectivity, interpolation gives the exact range for $`0 \le s \le 1` directly from the realization
domain. For all real $`0 \le s \le t`, classical membership then gives the lower bound
$`H^{t m}(M) \subseteq \operatorname{dom}(A^s)` without ellipticity. Taking $`t = s` shows that
every smooth function lies in the domain of every $`A^s`. For a strictly positive elliptic
realization of order $`m > 0`, the powers preserve smoothness because the levels $`H^{\tau m}(M)`
for $`\tau \ge 0` exhaust the nonnegative Sobolev scale.

The extension of $`P^k` is an isomorphism $`H^t(M) \to H^{t - k m}(M)` for every real $`t` when that
of $`P` to $`H^s(M) \to H^{s - m}(M)` is bijective for one $`s`
({forward}`TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective_of_bijective`), which
holds when $`A` is self-adjoint with compact resolvent and injective, without positivity
({forward}`TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective`).

For $`m > 0` the real powers act on the whole Sobolev scale: for real $`s \ge 0` and every real
$`t`, including negative orders, $`A^{-s}` extends from smooth functions to an isomorphism
$`H^t(M) \simeq H^{t + s m}(M)`
({forward (full := TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow)}`IsClassicalElliptic.exists_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow`).
This isomorphism is unique, and its inverse extends $`A^s`
({forward (full := TauCeti.IsClassicalElliptic.existsUnique_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow)}`IsClassicalElliptic.existsUnique_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow`).
For $`t \ge 0` it is the restriction of $`A^{-s}`, since $`H^t(M)` is the range of $`A^{-t / m}`
({forward (full := TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp_of_nonneg)}`exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp_of_nonneg`
in the namespace {name}`TauCeti.IsClassicalElliptic`). For $`t < 0` it is conjugate to the case
$`t + k m \ge 0` by the isomorphisms $`P^k : H^{r + k m}(M) \simeq H^r(M)`, since
$`A^{-s} = P^k A^{-s} A^{-k}` on smooth functions. For instance, on the circle with
$`A = 1 - \partial^2`, $`A^{-1/2}` is an isomorphism $`H^{-1} \simeq H^0`.

For elliptic $`P` with strictly positive self-adjoint realization $`A` and compact resolvent, the
negative powers $`A^{-\sigma}`, $`0 < \sigma < 1`, are Balakrishnan's resolvent integrals
$`\frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} (A + t)^{-1} \, dt`. Fix $`s \ge 0`.
Suppose that for $`t > 0` the bounded operators $`B(t)` on $`L^2(M, \mu)` take values in $`H^m(M)`
and satisfy $`(A + t) B(t) = 1 + R(t)`. If $`R` is a.e. strongly measurable and essentially bounded
on $`(0, \infty)` in the operator norm from $`L^2(M, \mu)` to $`H^{s m}(M)`, then $`A^{-\sigma}`
equals $`\frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} B(t) \, dt` up to a bounded operator
$`L^2(M, \mu) \to H^{s m}(M)`
({forward}`TauCeti.IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_integral_sub`). This
applies {name}`LinearPMap.exists_negPow_eq_integral_sub_comp_of_negPow_eq` using the isomorphism
$`A^{-s} : L^2(M, \mu) \simeq H^{s m}(M)`.

Such approximate resolvents come from right parametrices on the Sobolev scale. Suppose
$`(P - z) G z = 1 + V z` with $`G z : H^0(M) \to H^{s'}(M)`, $`s' \ge m`, and remainders
$`V z : H^0(M) \to H^{r'}(M)`, $`s m < r'`. In $`L^2(M, \mu)`, $`G z` is a right parametrix of
$`A - z` ({forward}`TauCeti.exists_mem_domain_chartSobolevRealization_sub_smul_eq_add`). If the
remainders are bounded uniformly in $`z`, and the $`G z` are continuous in $`z` as operators into
some $`H^{\rho}(M)`, $`\rho \le s'`, then the remainders are continuous into $`H^{s m}(M)`, by the
parametrix identity and Ehrling's inequality
({forward}`TauCeti.continuousOn_chartSobolevInclusion_comp_of_sub_smul_eq_add`). On a set of
spectral parameters containing the negative real axis, $`A^{-\sigma}` is then Balakrishnan's
integral of the $`G(-t)` up to an operator $`L^2(M, \mu) \to H^{s m}(M)`
({forward}`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`), whose
integrand is integrable in operator norm when $`r' > 0`
({forward}`TauCeti.integrableOn_rpow_smul_of_sub_smul_eq_add`), so that bounded operators may be
moved through the integral. If the parametrices are given only at $`-t` with $`t > T \ge 0`, as for
symbols that are elliptic with parameter only for large parameters, the integral runs over $`t > T`
and the integer powers $`A^{-(k + 1)}`, $`k < K`, with $`K \ge s`, make up for the missing part
({forward}`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add`).

## Main results

Unless stated otherwise, $`P` is elliptic of order $`m \ge 0` and its realization $`A` is strictly
positive and self-adjoint with compact resolvent.

* {forward}`TauCeti.greenOperator_pow_succ_chartSobolevRealization_pow`: $`G^{k + 1} P^k = G`
  even with a nontrivial kernel.
* {forward}`TauCeti.greenOperator_pow_chartSobolevRealization_pow`: for an injective realization,
  $`G^k` cancels the realization of $`P^k` on its domain.
* {forward}`TauCeti.negPow_natCast_toLp_pow_apply`,
  {forward}`TauCeti.pow_apply_eq_of_toLp_eq_negPow_natCast`: the inverse identities for $`A^{-k}`
  and $`P^k` on smooth functions.
* {forward}`TauCeti.IsClassicalElliptic.greenOperator_chartSobolevRealization_mem_range_iff`,
  {forward}`TauCeti.IsClassicalElliptic.greenOperator_pow_chartSobolevRealization_mem_range_iff`:
  $`G` gains exactly $`m` orders, and $`G^k` exactly $`k m` orders, on every $`H^t(M)`, $`t \ge 0`.
* {forward}`TauCeti.IsClassicalElliptic.range_greenOperator_pow_chartSobolevRealization`: the range
  of $`G^k` is $`H^{k m}(M)` for an injective realization, without positivity.
* {forward}`TauCeti.posPow_natCast_chartSobolevRealization_toLp`: on smooth
  functions, $`A^k` is $`P^k`.
* {forward}`TauCeti.IsClassicalElliptic.range_negPow_chartSobolevRealization`,
  {forward}`TauCeti.IsClassicalElliptic.domain_posPow_chartSobolevRealization`: for real $`s \ge 0`,
  the range of $`A^{-s}` and the domain of $`A^s` are $`H^{s m}(M)`.
* {forward}`TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow`,
  {forward}`TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_posPow`: for real $`s \ge 0`,
  $`A^{-s}` is an isomorphism of $`L^2(M, \mu)` onto $`H^{s m}(M)`, and the norm of $`H^{s m}(M)` is
  equivalent to $`\|A^s x\|`.
* {forward (full := TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp)}`IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp`,
  {forward}`TauCeti.IsClassicalElliptic.negPow_chartSobolevRealization_mem_range_iff`: for real
  $`\sigma, \tau \ge 0`, $`A^{-\sigma}` is an isomorphism of $`H^{\tau m}(M)` onto
  $`H^{(\sigma + \tau) m}(M)`.
* {forward}`TauCeti.range_negPow_chartSobolevRealization_of_le_one`: $`A^{-\theta}` has range
  $`H^{\theta m}(M)` for $`0 \le \theta \le 1`, without ellipticity.
* {forward}`TauCeti.chartSobolevToLp_mem_domain_posPow`:
  $`H^{s m}(M) \subseteq \operatorname{dom}(A^s)` without ellipticity.
* {forward}`TauCeti.range_chartSobolevToLp_subset_domain_posPow_chartSobolevRealization`:
  $`H^{t m}(M) \subseteq \operatorname{dom}(A^s)` for real $`0 \le s \le t` without ellipticity.
* {forward}`TauCeti.IsClassicalElliptic.domain_posPow_chartSobolevRealization_subset_range`: the
  reduced domain $`\operatorname{ran}(G^s)` lies in $`H^{j m}(M)` for natural $`j \le s`, even with
  kernel.
* {forward}`TauCeti.toLp_mem_domain_posPow_chartSobolevRealization`: smooth functions
  lie in the domain of every $`A^s`.
* {forward}`TauCeti.IsClassicalElliptic.exists_toLp_eq_negPow_chartSobolevRealization_toLp`,
  {forward}`TauCeti.IsClassicalElliptic.exists_toLp_eq_posPow_chartSobolevRealization_toLp`: for
  $`m > 0`, the real powers preserve smooth functions.
* {forward}`TauCeti.IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_integral_sub`:
  $`A^{-\sigma}` is the integral of approximate resolvents up to an operator with values in
  $`H^{s m}(M)` when the remainders are a.e. strongly measurable and essentially bounded into
  $`H^{s m}(M)`.
* {forward}`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`: the same
  for right parametrices $`(P - z) G z = 1 + V z` under the regularity and continuity hypotheses
  above, with $`G(-t)` read in $`L^2(M, \mu)`.
* {forward}`TauCeti.integrableOn_rpow_smul_of_sub_smul_eq_add`: the integrand
  $`t^{-\sigma} G(-t)` of that integral is integrable on $`(0, \infty)` in operator norm.
* {forward}`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add`:
  the same for parametrices given only at the spectral parameters $`-t`, $`t > T`, with a
  combination of integer powers $`A^{-(k + 1)}` added.
* {forward}`TauCeti.IsClassicalElliptic.posPow_natCast_eq_chartSobolevRealization_pow`: $`A^k` is
  the realization of $`P^k` with domain $`H^{k m}(M)`.
* {forward}`TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective_of_bijective`: if $`P`
  is an isomorphism $`H^s(M) \to H^{s - m}(M)` for one $`s`, then $`P^k` is an isomorphism
  $`H^t(M) \to H^{t - k m}(M)` for all $`k` and $`t`.
* {forward}`TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective`: $`P^k` is an
  isomorphism $`H^t(M) \to H^{t - k m}(M)` assuming injectivity in place of strict positivity.
* {forward (full := TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp_of_nonneg)}`exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp_of_nonneg`
  (in the namespace {name}`TauCeti.IsClassicalElliptic`): for real $`s, t \ge 0` and $`m > 0`,
  $`A^{-s}` restricts to an isomorphism $`H^t(M) \simeq H^{t + s m}(M)`.
* {forward (full := TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow)}`IsClassicalElliptic.exists_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow`:
  for $`m > 0`, real $`s \ge 0` and every real $`t`, $`A^{-s}` extends to an isomorphism
  $`H^t(M) \simeq H^{t + s m}(M)`.
* {forward (full := TauCeti.IsClassicalElliptic.existsUnique_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow)}`IsClassicalElliptic.existsUnique_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow`:
  this isomorphism is unique, and its inverse extends $`A^s`.

The smooth inverse identities and their use in the change of Sobolev order follow the proof
pattern in {module -checked}`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power`.

## References

* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator) and Chapter I, §8 (elliptic operators on a
  compact manifold as closed operators in $`L^2`).
* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* H. Triebel, _Interpolation Theory, Function Spaces, Differential Operators_, North-Holland,
  1978, §1.18.10 (the domains of the fractional powers of a positive self-adjoint operator are
  complex interpolation spaces).
-/

/- The proofs of Green cancellation with kernel, the reduced domain bound, the lower bound
without ellipticity and preservation of smoothness by Green powers adapt the corresponding
vector bundle proofs from Tau Ceti PR #60271. -/

public section

noncomputable section

open MeasureTheory Set OpenPartialHomeomorph TauCeti.CompatibleCouple
open scoped ENNReal NNReal ContDiff Manifold Distributions BesselPotentialSpace InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ} {ι : Type*} [Fintype ι]
  {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  {hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}

section GreenOperator

variable {hm : 0 ≤ m} (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent)

/-! ### The Green operator gains $`m` derivatives -/

/-- *The Green operator gains {lean}`m` orders.* On a compact manifold, let {lean}`P` be an elliptic
classical pseudodifferential operator of order $`m \ge 0` whose realization $`A` in $`L^2(M, \mu)`
is self-adjoint with compact resolvent, and let $`G` be its Green operator. For $`f \in L^2(M, \mu)`
and $`t \ge 0`, $`G f \in H^{t + m}(M)` if and only if $`f \in H^t(M)`. -/
theorem IsClassicalElliptic.greenOperator_chartSobolevRealization_mem_range_iff
    (hPe : IsClassicalElliptic m P) {t : ℝ} (ht : 0 ≤ t) (f : Lp ℂ 2 μ) :
    (chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h f ∈
        range (chartSobolevToLp μ hc ψ hμ hψ (add_nonneg ht hm)) ↔
      f ∈ range (chartSobolevToLp μ hc ψ hμ hψ ht) := by
  have := h.hasOrthogonalProjection_ker
  set A := chartSobolevRealization hμ hc ψ hψ P hm
  -- `A (G f) = f - Π f`, where the projection `Π f` onto the kernel of `A` is smooth.
  rw [← hPe.chartSobolevRealization_apply_mem_range_iff hμ hc ψ hψ hm ht
      ⟨_, A.greenOperator_mem_domain hA h f⟩, LinearPMap.apply_greenOperator]
  obtain ⟨w, hw⟩ := hPe.ker_chartSobolevRealization_subset_range_chartSobolevToLp hμ hc ψ hψ hm
    ht (A.ker.starProjection_apply_mem f)
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z + w, by rw [map_add, hz, hw, sub_add_cancel]⟩
  · rintro ⟨z, hz⟩
    exact ⟨z - w, by rw [map_sub, hz, hw]⟩

/-- *The powers of the Green operator.* On a compact manifold, let {lean}`P` be an elliptic
classical pseudodifferential operator of order $`m \ge 0` whose realization $`A` in $`L^2(M, \mu)`
is self-adjoint with compact resolvent, and let $`G` be its Green operator. For
$`f \in L^2(M, \mu)`, $`t \ge 0` and every natural number {lean}`k`, $`G^k f \in H^{t + k m}(M)` if
and only if $`f \in H^t(M)`. -/
theorem IsClassicalElliptic.greenOperator_pow_chartSobolevRealization_mem_range_iff
    (hPe : IsClassicalElliptic m P) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (f : Lp ℂ 2 μ) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h ^ k) f ∈
        range (chartSobolevToLp μ hc ψ hμ hψ
          (add_nonneg ht (mul_nonneg k.cast_nonneg hm))) ↔
      f ∈ range (chartSobolevToLp μ hc ψ hμ hψ ht) := by
  induction k generalizing t f with
  | zero =>
    rw [pow_zero, one_apply_eq_self,
      range_chartSobolevToLp_congr hc ψ hμ hψ (show t + ((0 : ℕ) : ℝ) * m = t by simp) _ ht]
  | succ k ih =>
    -- `G ^ (k + 1) f = G ^ k (G f)`, and `t + (k + 1) m = (t + m) + k m`.
    rw [pow_succ, mul_apply_eq_comp,
      range_chartSobolevToLp_congr hc ψ hμ hψ
        (show t + ((k + 1 : ℕ) : ℝ) * m = t + m + k * m by push_cast; ring) _
        (add_nonneg (add_nonneg ht hm) (mul_nonneg k.cast_nonneg hm)),
      ih (add_nonneg ht hm), hPe.greenOperator_chartSobolevRealization_mem_range_iff hA h ht]

/-! ### The range of $`G^k` -/

/-- Green regularity at order zero puts the image of $`G^k` in $`H^{k m}(M)`, even if the kernel
is nontrivial. -/
private theorem IsClassicalElliptic.greenOperator_pow_mem_range_chartSobolevToLp
    (hPe : IsClassicalElliptic m P)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
    (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent) (k : ℕ) (g : Lp ℂ 2 μ) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h ^ k) g ∈
      range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm)) := by
  have hG := hPe.greenOperator_pow_chartSobolevRealization_mem_range_iff hA h k (le_refl 0) g
  rw [range_chartSobolevToLp_congr hc ψ hμ hψ (zero_add _) _ (mul_nonneg k.cast_nonneg hm),
    chartSobolevToLp_zero] at hG
  exact hG.2 ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).surjective g)

/-- For $`r = k m` and $`u \in H^r(M)`, the order-{lean}`r` realization of $`P^k` satisfies
$`G^{k + 1} P^k u = G u`, even when the realization of {lean}`P` has nontrivial kernel. -/
private theorem greenOperator_pow_succ_chartSobolevRealization_pow_of_eq
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hkr : k * m = r) :
    ∀ u : (chartSobolevRealization hμ hc ψ hψ (P ^ k) hr).domain,
      (LinearPMap.greenOperator _ hA h ^ (k + 1))
        (chartSobolevRealization hμ hc ψ hψ (P ^ k) hr u) = LinearPMap.greenOperator _ hA h u := by
  -- Generalizing `r` lets the base case specialize to the realization of order zero.
  induction k generalizing r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hkr.symm
    rw [pow_one, pow_zero P, chartSobolevRealization_one]
    exact fun u ↦ congrArg (LinearPMap.greenOperator _ hA h)
      (LinearMap.toPMap_apply LinearMap.id ⊤ u)
  | succ k ih =>
    have hPk := pow_mem_classicalPseudodifferentialOperators hP k
    have hkm : (0 : ℝ) ≤ k * m := mul_nonneg k.cast_nonneg hm
    have hkmr : k * m + m = r := by rw [← hkr]; push_cast; ring
    rw [pow_succ P k, Module.End.mul_eq_comp]
    intro u
    obtain ⟨hf, hPf, heq⟩ :=
      chartSobolevRealization_comp_apply hμ hc ψ hψ hm hkm hr hP hPk hkmr u
    have := h.hasOrthogonalProjection_ker
    rw [← heq, pow_succ', mul_apply_eq_comp, ih hkm rfl ⟨_, hPf⟩,
      LinearPMap.greenOperator_apply_apply, map_sub, LinearPMap.greenOperator_apply_of_mem_ker hA h
        (Submodule.starProjection_apply_mem _ _), sub_zero]

/-- Let {lean}`P` be classical of order $`m \ge 0` with self-adjoint realization and compact
resolvent. On $`H^{k m}(M)`, the extra factor of $`G` removes the projection onto the kernel, giving
$`G^{k + 1} P^k = G` even when the kernel is nontrivial. -/
theorem greenOperator_pow_succ_chartSobolevRealization_pow
    (hP : P ∈ classicalPseudodifferentialOperators m) (k : ℕ)
    (u : (chartSobolevRealization hμ hc ψ hψ (P ^ k) (mul_nonneg k.cast_nonneg hm)).domain) :
    (LinearPMap.greenOperator _ hA h ^ (k + 1))
      (chartSobolevRealization hμ hc ψ hψ (P ^ k) (mul_nonneg k.cast_nonneg hm) u) =
        LinearPMap.greenOperator _ hA h u :=
  greenOperator_pow_succ_chartSobolevRealization_pow_of_eq hA h hP k _ rfl u

/-- *Green powers cancel integer powers.* For a classical operator {lean}`P` of order $`m \ge 0`
whose realization is self-adjoint and injective with compact resolvent, $`G^k` is a left inverse to
the realization of $`P^k` on $`H^{k m}(M)`. Neither ellipticity nor positivity is needed. -/
theorem greenOperator_pow_chartSobolevRealization_pow
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥) (k : ℕ)
    (u : (chartSobolevRealization hμ hc ψ hψ (P ^ k) (mul_nonneg k.cast_nonneg hm)).domain) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h ^ k)
      (chartSobolevRealization hμ hc ψ hψ (P ^ k) (mul_nonneg k.cast_nonneg hm) u) = u := by
  apply LinearPMap.greenOperator_injective hA h hker
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact greenOperator_pow_succ_chartSobolevRealization_pow hA h hP k u

/-- *The range of $`G^k` is $`H^{k m}(M)`.* Let {lean}`P` be elliptic of order $`m \ge 0`, with a
self-adjoint injective realization $`A` in $`L^2(M, \mu)` that has compact resolvent, and Green
operator $`G = A^{-1}`. For every $`k : \mathbb{N}`, the range of $`G^k` is the image of
$`H^{k m}(M)` in $`L^2(M, \mu)`. -/
theorem IsClassicalElliptic.range_greenOperator_pow_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (k : ℕ) :
    LinearMap.range (((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h ^ k :
        Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) =
      LinearMap.range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm) :
        chartSobolevSpace hc ψ (k * m) →ₗ[ℂ] _) := by
  have hk : (0 : ℝ) ≤ k * m := mul_nonneg k.cast_nonneg hm
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact hPe.greenOperator_pow_mem_range_chartSobolevToLp hA h k g
  · intro hf
    have hu := (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ (P ^ k) hk).2 hf
    have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
    exact ⟨_, greenOperator_pow_chartSobolevRealization_pow hA h hP hker k ⟨f, hu⟩⟩

/-- *Upper bound for the reduced domain.* Let {lean}`P` be elliptic of order $`m \ge 0` with
self-adjoint realization $`A` and compact resolvent. For natural $`k \le s`, the reduced domain
$`\operatorname{ran}(G^s)` of {name}`LinearPMap.posPow` lies in $`H^{k m}(M)`. For nonnegative $`A`
and $`s > 0` this domain omits nonzero kernel vectors even though the usual spectral power acts on
them. If the Green operator is not nonnegative, its real power is zero by convention. -/
theorem IsClassicalElliptic.domain_posPow_chartSobolevRealization_subset_range
    (hPe : IsClassicalElliptic m P) {s : ℝ≥0} {k : ℕ} (hks : k ≤ s) :
    (((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain : Set (Lp ℂ 2 μ)) ⊆
      range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm)) := by
  intro f hf
  by_cases hG : 0 ≤ LinearPMap.greenOperator _ hA h
  · have hpos := (LinearPMap.greenOperator_nonneg_iff hA h).mp hG
    have hk : f ∈ ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k).domain :=
      LinearPMap.posPow_domain_antitone hks hf
    rw [LinearPMap.posPow_domain, LinearPMap.negPow_natCast hpos] at hk
    obtain ⟨g, rfl⟩ := hk
    exact hPe.greenOperator_pow_mem_range_chartSobolevToLp hA h k g
  · rw [LinearPMap.posPow_domain, LinearPMap.negPow_eq_zero_of_not_nonneg hG] at hf
    obtain ⟨g, rfl⟩ := hf
    exact ⟨0, map_zero _⟩

end GreenOperator

section DomainBounds

variable {hm : 0 ≤ m} (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ hc ψ hψ P hm u, (u : Lp ℂ 2 μ)⟫_ℂ)

variable (hP : P ∈ classicalPseudodifferentialOperators m)
  (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)

include hpos hker

/-! ### Fractional powers on the interpolation interval -/

/-- *The range of $`A^{-\theta}` for $`0 \le \theta \le 1`*, by complex interpolation. For a
strictly positive self-adjoint realization with compact resolvent, this uses only its domain
$`H^m(M)`, without a classical membership or ellipticity assumption. The isomorphisms
$`H^0(M) \simeq L^2(M, \mu)` and $`A^{-1} : L^2(M, \mu) \simeq H^m(M)` identify the couple
$`(H^0(M), H^m(M))` with $`(L^2(M, \mu), \operatorname{dom}(A))`, so $`A^{-\theta}` is an
isomorphism of $`L^2(M, \mu)` onto $`[H^0(M), H^m(M)]_{\theta} = H^{\theta m}(M)`. -/
theorem range_negPow_chartSobolevRealization_of_le_one
    {θ : ℝ≥0} (hθ : θ ≤ 1) :
    LinearMap.range ((chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h θ :
        Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) =
      LinearMap.range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg θ.coe_nonneg hm) :
        chartSobolevSpace hc ψ (θ * m) →ₗ[ℂ] _) := by
  -- At exponent one the range is the domain of the realization.
  obtain ⟨e₁, he₁⟩ := ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq
    (LinearPMap.negPow _ hA h 1) _ (LinearPMap.negPow_injective hpos hker 1)
    (chartSobolevToLp_injective hc ψ hμ hψ hm) <| by
      rw [← LinearPMap.posPow_domain, LinearPMap.posPow_one hpos hker]
      exact Submodule.ext fun _ ↦ mem_domain_chartSobolevRealization_iff hμ hc ψ hψ P hm
  have h0 : (0 : ℝ) ≤ min 0 m := le_min le_rfl hm
  obtain ⟨E₁, hE₁⟩ := LinearPMap.exists_continuousLinearEquiv_complexMethodSpace_eq_negPow hA h
    hpos hker (chartSobolevCouple hc ψ 0 m)
    (j := (chartSobolevToLp μ hc ψ hμ hψ h0 : chartSobolevSpace hc ψ (min 0 m) →ₗ[ℂ] _))
    (chartSobolevToLp_injective hc ψ hμ hψ h0) (chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm e₁
    (fun f ↦ by simp [chartSobolevToLp_chartSobolevInclusion, chartSobolevToLp_zero])
    (fun f ↦ by simpa [chartSobolevToLp_chartSobolevInclusion] using DFunLike.congr_fun he₁ f) hθ
  have hθ' : (θ : ℝ) ∈ Icc 0 1 := ⟨θ.coe_nonneg, by exact_mod_cast hθ⟩
  have hle : min 0 m ≤ (1 - θ) * 0 + θ * m :=
    Convex.min_le_combo _ _ (sub_nonneg.2 hθ'.2) hθ'.1 (sub_add_cancel 1 _)
  -- `L²(M, μ) ≃ [H⁰(M), H^m(M)]_θ ≃ H^{θ m}(M)`, read in `L²(M, μ)`, is `A^{-θ}`.
  set E₂ := chartSobolevComplexMethodEquiv hc ψ 0 m hψ hθ'
  have hE (f : Lp ℂ 2 μ) : chartSobolevToLp μ hc ψ hμ hψ (h0.trans hle) (E₂ (E₁ f)) =
      (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h θ f := by
    rw [← chartSobolevToLp_chartSobolevInclusion hc ψ hμ hψ h0 hle,
      chartSobolevInclusion_chartSobolevComplexMethodEquiv]
    exact hE₁ f
  refine SetLike.coe_injective ?_
  simp only [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [range_chartSobolevToLp_congr hc ψ hμ hψ (by simp) _ (h0.trans hle)]
  ext f
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨E₂ (E₁ g), (hE g).trans hg⟩, fun ⟨y, hy⟩ ↦ ⟨E₁.symm (E₂.symm y), ?_⟩⟩
  rw [← hE, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hy]

/-! ### Lower bounds without ellipticity -/

include hP

/-- For a classical operator of order $`m \ge 0` with strictly positive self-adjoint realization
$`A` and compact resolvent, the domain of $`A^s` contains $`H^{s m}(M)` for every real $`s \ge 0`.
-/
theorem chartSobolevToLp_mem_domain_posPow
    {s : ℝ≥0} (x : chartSobolevSpace hc ψ (s * m)) :
    chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) x ∈
      ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain := by
  -- Split `s = k + θ`. Then `P^k x` lies in `H^{θ m}`, the range of `A^{-θ}`.
  obtain ⟨k, θ, hθ, rfl⟩ : ∃ (k : ℕ) (θ : ℝ≥0), θ ≤ 1 ∧ s = k + θ :=
    ⟨⌊s⌋₊, s - ⌊s⌋₊, tsub_le_iff_left.2 (Nat.lt_floor_add_one s).le,
      (add_tsub_cancel_of_le (Nat.floor_le (by positivity))).symm⟩
  have hkm := mul_nonneg k.cast_nonneg hm
  have hθm := mul_nonneg θ.coe_nonneg hm
  have hsum : θ * m + k * m = ((k + θ : ℝ≥0) : ℝ) * m := by push_cast; ring
  -- The outer zero operator serves only to specify its domain `H^{θ m}`. The composition
  -- theorem then gives both `x ∈ dom P^k` and `P^k x ∈ H^{θ m}`.
  have hr := mul_nonneg (k + θ : ℝ≥0).coe_nonneg hm
  obtain ⟨hx, hPx, -⟩ := chartSobolevRealization_comp_apply hμ hc ψ hψ hkm hθm hr
    (pow_mem_classicalPseudodifferentialOperators hP k) (Q := 0) (Submodule.zero_mem _) hsum
    ⟨_, chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ _ hr x⟩
  have hB : chartSobolevRealization hμ hc ψ hψ (P ^ k) hkm ⟨_, hx⟩ ∈ LinearMap.range
      (LinearPMap.negPow _ hA h θ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) := by
    rw [range_negPow_chartSobolevRealization_of_le_one hA h hpos hker hθ]
    exact (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ 0 hθm).mp hPx
  obtain ⟨g, hg⟩ := hB
  rw [LinearPMap.posPow_domain, LinearPMap.negPow_add hpos, LinearPMap.negPow_natCast hpos]
  refine ⟨g, ?_⟩
  rw [ContinuousLinearMap.coe_coe] at hg
  rw [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, hg]
  exact greenOperator_pow_chartSobolevRealization_pow hA h hP hker k ⟨_, hx⟩

/-- *Lower bound for the domains of real powers.* For a classical operator of order $`m \ge 0` with
strictly positive self-adjoint realization and compact resolvent,
$`H^{t m}(M) \subseteq \operatorname{dom}(A^s)` for all real $`0 \le s \le t`. -/
theorem range_chartSobolevToLp_subset_domain_posPow_chartSobolevRealization
    {s t : ℝ≥0} (hst : s ≤ t) :
    range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg t.coe_nonneg hm)) ⊆
      (((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain : Set (Lp ℂ 2 μ)) := by
  rintro _ ⟨x, rfl⟩
  exact LinearPMap.posPow_domain_antitone hst
    (chartSobolevToLp_mem_domain_posPow hA h hpos hP hker x)

/-! ### Evaluation on smooth functions -/

/-- *Smooth functions lie in the domains of the positive powers.* On a compact manifold, let
{lean}`P` be a classical pseudodifferential operator of order $`m \ge 0` whose realization $`A`
in $`L^2(M, \mu)` is self-adjoint with compact resolvent and strictly positive. For every real
$`s \ge 0`, every smooth function lies in the domain of $`A^s`. -/
theorem toLp_mem_domain_posPow_chartSobolevRealization
    (s : ℝ≥0) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) ∈
      ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain :=
  range_chartSobolevToLp_subset_domain_posPow_chartSobolevRealization hA h hpos hP hker
    (le_refl s) ⟨_, chartSobolevToLp_toChartSobolevSpace hc ψ hμ hψ _ u⟩

/-- *On smooth functions, $`A^{-k}` inverts $`P^k`.* For a classical operator of order $`m \ge 0`
with strictly positive self-adjoint realization and compact resolvent, applying $`A^{-k}` to
the class of $`P^k u` in $`L^2` recovers the class of {lean}`u`. -/
theorem negPow_natCast_toLp_pow_apply
    (k : ℕ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h k
        (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass ((P ^ k) u))) =
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) := by
  rw [LinearPMap.negPow_natCast hpos,
    ← chartSobolevRealization_toLp hμ hc ψ hψ (P ^ k) (mul_nonneg k.cast_nonneg hm)
      (pow_mem_classicalPseudodifferentialOperators hP k)]
  exact greenOperator_pow_chartSobolevRealization_pow hA h hP hker k _

/-- *On smooth functions, $`A^k` is $`P^k`.* Let {lean}`P` be classical of order $`m \ge 0`, with a
strictly positive self-adjoint realization $`A` in $`L^2(M, \mu)` that has compact resolvent. For
every $`k : \mathbb{N}` and every smooth function {lean}`u`, the spectral power $`A^k` sends the
class of {lean}`u` in $`L^2` to the class of $`P^k u`. -/
theorem posPow_natCast_chartSobolevRealization_toLp
    (k : ℕ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k
        ⟨ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u),
          toLp_mem_domain_posPow_chartSobolevRealization hA h hpos hP hker k u⟩ =
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass ((P ^ k) u)) := by
  rw [LinearPMap.posPow_apply_eq_iff hpos hker]
  exact (negPow_natCast_toLp_pow_apply hA h hpos hP hker k u).symm

/-- Let {lean}`P` be classical of order $`m \ge 0` with strictly positive self-adjoint realization
$`A` and compact resolvent. If smooth {lean}`u` and {lean}`w` satisfy $`w = A^{-k} u` in
$`L^2(M, \mu)`, then $`P^k w = u` as smooth functions. -/
theorem pow_apply_eq_of_toLp_eq_negPow_natCast
    (k : ℕ)
    {w u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hwu : ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass w) =
      (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h k
        (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u))) : (P ^ k) w = u := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  apply ContMDiffMap.toL2_injective μ
  rw [ContMDiffMap.toL2_apply, ContMDiffMap.toL2_apply]
  exact LinearPMap.negPow_injective (hA := hA) (h := h) hpos hker k
    ((negPow_natCast_toLp_pow_apply hA h hpos hP hker k w).trans hwu)

end DomainBounds

section RealizationPow

/-! ### $`A^k` is the realization of $`P^k` -/

variable (hμ hc ψ hψ) (hPe : IsClassicalElliptic m P) (hm : 0 ≤ m)
  (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ hc ψ hψ P hm u, (u : Lp ℂ 2 μ)⟫_ℂ)
  (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)

include hPe hker hpos

/-- *Integer powers of a positive elliptic operator.* On a compact manifold, let {lean}`P` be an
elliptic classical pseudodifferential operator of order $`m \ge 0` whose realization $`A` in
$`L^2(M, \mu)`, with domain $`H^m(M)`, is self-adjoint with compact resolvent and strictly positive.
Then for every $`k : \mathbb{N}` the spectral power $`A^k` ({name}`LinearPMap.posPow`) is the
realization of $`P^k` in $`L^2(M, \mu)`, with domain $`H^{k m}(M)`. -/
theorem IsClassicalElliptic.posPow_natCast_eq_chartSobolevRealization_pow (k : ℕ) :
    (chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k =
      chartSobolevRealization hμ hc ψ hψ (P ^ k) (mul_nonneg k.cast_nonneg hm) := by
  refine LinearPMap.ext ?_ fun x _ hx ↦ ?_
  · rw [LinearPMap.posPow_domain, LinearPMap.negPow_natCast hpos,
      hPe.range_greenOperator_pow_chartSobolevRealization hA h hker]
    ext f
    exact (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ _ _).symm
  · rw [LinearPMap.posPow_apply_eq_iff hpos hker, LinearPMap.negPow_natCast hpos]
    have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
    exact (greenOperator_pow_chartSobolevRealization_pow hA h hP hker k ⟨x, hx⟩).symm

end RealizationPow

section SpectralPowers

variable {hm : 0 ≤ m} (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ hc ψ hψ P hm u, (u : Lp ℂ 2 μ)⟫_ℂ)
  (hPe : IsClassicalElliptic m P)
  (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)

include hpos hPe hker

/-! ### The domains of the real powers -/

/-- *The range of $`A^{-s}` is $`H^{s m}(M)`.* Let {lean}`P` be elliptic of order $`m \ge 0`, with a
strictly positive self-adjoint realization $`A` in $`L^2(M, \mu)` that has compact resolvent. For
every real $`s \ge 0`, the range of the spectral power $`A^{-s}` is the image of $`H^{s m}(M)` in
$`L^2(M, \mu)`. -/
theorem IsClassicalElliptic.range_negPow_chartSobolevRealization
    (s : ℝ≥0) :
    LinearMap.range ((chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h s :
        Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) =
      LinearMap.range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) :
        chartSobolevSpace hc ψ (s * m) →ₗ[ℂ] _) := by
  -- `A^{-k} = G^k` maps `H^{θ m}(M)` exactly into `H^{(k + θ) m}(M) ⊆ H^{k m}(M)`.
  refine LinearPMap.range_negPow_eq_of_le_one hpos (Y := fun r ↦ LinearMap.range
      (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg r.coe_nonneg hm) :
        chartSobolevSpace hc ψ (r * m) →ₗ[ℂ] _))
    (fun θ hθ ↦ range_negPow_chartSobolevRealization_of_le_one hA h hpos hker hθ)
    (fun k θ _ ↦ ?_) (fun k θ _ f ↦ ?_) s
  · rw [← LinearPMap.posPow_domain]
    have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
    exact range_chartSobolevToLp_subset_domain_posPow_chartSobolevRealization hA h hpos hP hker
      (le_self_add : (k : ℝ≥0) ≤ k + θ)
  · have hG := hPe.greenOperator_pow_chartSobolevRealization_mem_range_iff hA h k
      (mul_nonneg θ.coe_nonneg hm) f
    rw [range_chartSobolevToLp_congr hc ψ hμ hψ
      (show θ * m + k * m = ((k + θ : ℝ≥0) : ℝ) * m by push_cast; ring) _
      (mul_nonneg (k + θ : ℝ≥0).coe_nonneg hm)] at hG
    rw [LinearPMap.negPow_natCast hpos]
    exact hG

/-- *The domain of $`A^s` is $`H^{s m}(M)`.* On a compact manifold, let {lean}`P` be an elliptic
classical pseudodifferential operator of order $`m \ge 0` whose realization $`A` in $`L^2(M, \mu)`,
with domain $`H^m(M)`, is self-adjoint with compact resolvent and strictly positive. For every real
$`s \ge 0`, the domain of the spectral power $`A^s` is the image of $`H^{s m}(M)` in $`L^2(M, \mu)`.
-/
theorem IsClassicalElliptic.domain_posPow_chartSobolevRealization
    (s : ℝ≥0) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain =
      LinearMap.range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) :
        chartSobolevSpace hc ψ (s * m) →ₗ[ℂ] _) := by
  rw [LinearPMap.posPow_domain, hPe.range_negPow_chartSobolevRealization hA h hpos hker]

/-! ### Isomorphisms and norms for real powers -/

/-- *$`A^{-s}` is an isomorphism of $`L^2(M, \mu)` onto $`H^{s m}(M)`.* Let {lean}`P` be elliptic of
order $`m \ge 0`, with a strictly positive self-adjoint realization $`A` in $`L^2(M, \mu)` that has
compact resolvent. For every real $`s \ge 0`, there is an isomorphism of Banach spaces
$`e : L^2(M, \mu) \simeq H^{s m}(M)` whose composition with the inclusion
$`H^{s m}(M) \subseteq L^2(M, \mu)` is the spectral power $`A^{-s}`. -/
theorem IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow
    (s : ℝ≥0) :
    ∃ e : Lp ℂ 2 μ ≃L[ℂ] chartSobolevSpace hc ψ (s * m), ∀ f,
      chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) (e f) =
        (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h s f := by
  obtain ⟨e, he⟩ := ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq
    ((chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h s) _
    (LinearPMap.negPow_injective hpos hker s)
    (chartSobolevToLp_injective hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm))
    (hPe.range_negPow_chartSobolevRealization hA h hpos hker s)
  exact ⟨e, DFunLike.congr_fun he⟩

/-- *The Sobolev norm of $`H^{s m}(M)` is equivalent to the norm $`\|A^s x\|`.* Let {lean}`P` be
elliptic of order $`m \ge 0`, with a strictly positive self-adjoint realization $`A` in
$`L^2(M, \mu)` that has compact resolvent. For every real $`s \ge 0` there is a constant $`C` such
that for all $`x \in H^{s m}(M)`, $`\|x\|_{H^{s m}} \le C \|A^s x\|` and
$`\|A^s x\| \le C \|x\|_{H^{s m}}`, the norms of $`A^s x` taken in $`L^2(M, \mu)`. -/
theorem IsClassicalElliptic.exists_norm_le_mul_norm_posPow
    (s : ℝ≥0) :
    ∃ C, ∀ x : chartSobolevSpace hc ψ (s * m),
      ‖x‖ ≤ C * ‖(chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s
        ⟨_, chartSobolevToLp_mem_domain_posPow hA h hpos
          (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)) hker x⟩‖ ∧
      ‖(chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s
        ⟨_, chartSobolevToLp_mem_domain_posPow hA h hpos
          (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)) hker x⟩‖ ≤
        C * ‖x‖ := by
  obtain ⟨e, he⟩ := hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker s
  obtain ⟨C, hC⟩ := LinearPMap.exists_norm_le_mul_norm_posPow_of_negPow_eq hpos hker e he
  exact ⟨C, fun x ↦ hC x _⟩

/-! ### Shifting the Sobolev order -/

/-- *$`A^{-\sigma}` is an isomorphism of $`H^{\tau m}(M)` onto $`H^{(\sigma + \tau) m}(M)`.* Let
{lean}`P` be elliptic of order $`m \ge 0`, with a strictly positive self-adjoint realization $`A` in
$`L^2(M, \mu)` that has compact resolvent. For all real $`\sigma, \tau \ge 0`, there is an
isomorphism of Banach spaces $`e : H^{\tau m}(M) \simeq H^{(\sigma + \tau) m}(M)` that is
$`A^{-\sigma}` read in $`L^2(M, \mu)`. -/
theorem IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp
    (σ τ : ℝ≥0) :
    ∃ e : chartSobolevSpace hc ψ (τ * m) ≃L[ℂ] chartSobolevSpace hc ψ ((σ + τ : ℝ≥0) * m), ∀ x,
      chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg (σ + τ).coe_nonneg hm) (e x) =
        (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h σ
          (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg τ.coe_nonneg hm) x) := by
  obtain ⟨eτ, heτ⟩ := hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker τ
  obtain ⟨eστ, heστ⟩ :=
    hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker (σ + τ)
  exact LinearPMap.exists_continuousLinearEquiv_eq_negPow_of_negPow_eq hpos eτ heτ eστ heστ

/-- *$`A^{-\sigma}` gains exactly $`\sigma m` orders.* Let {lean}`P` be elliptic of order
$`m \ge 0`, with a strictly positive self-adjoint realization $`A` in $`L^2(M, \mu)` that has
compact resolvent. For $`f \in L^2(M, \mu)` and real $`\sigma, \tau \ge 0`,
$`A^{-\sigma} f \in H^{(\sigma + \tau) m}(M)` if and only if $`f \in H^{\tau m}(M)`. -/
theorem IsClassicalElliptic.negPow_chartSobolevRealization_mem_range_iff
    (σ τ : ℝ≥0) (f : Lp ℂ 2 μ) :
    (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h σ f ∈
        range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg (σ + τ).coe_nonneg hm)) ↔
      f ∈ range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg τ.coe_nonneg hm)) := by
  obtain ⟨eτ, heτ⟩ := hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker τ
  obtain ⟨eστ, heστ⟩ :=
    hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker (σ + τ)
  exact LinearPMap.negPow_mem_range_iff_of_negPow_eq hpos hker eτ heτ eστ heστ f

end SpectralPowers

/-! ### Smooth functions -/

section Smooth

variable (hm : 0 < m) (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm.le))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent)
  (hker : (chartSobolevRealization hμ hc ψ hψ P hm.le).ker = ⊥)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm.le).domain,
    0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ hc ψ hψ P hm.le u) (u : Lp ℂ 2 μ)))

/-- *The negative powers preserve smoothness.* On a compact manifold, let {lean}`P` be an elliptic
classical pseudodifferential operator of order $`m > 0` whose realization $`A` in $`L^2(M, \mu)` is
self-adjoint with compact resolvent. Every power $`G^s`, $`s \ge 0`, of the Green operator maps
smooth functions to smooth functions, even with a nontrivial kernel. If $`G` is not nonnegative,
its real power is zero by convention. -/
theorem IsClassicalElliptic.exists_toLp_eq_negPow_chartSobolevRealization_toLp
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass v) =
        (chartSobolevRealization hμ hc ψ hψ P hm.le).negPow hA h s
          (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u)) := by
  refine (exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp hc ψ hμ hψ _).2 fun t ht ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge (t / m)
  have hkm := mul_nonneg k.cast_nonneg hm.le
  refine range_chartSobolevToLp_subset hc ψ hμ hψ ht ((div_le_iff₀ hm).1 hk) ?_
  -- Apply Green regularity to `G G^s u = G^{k + 1} G^s P^k u`.
  have hsucc : k * m + m = ((k + 1 : ℕ) : ℝ) * m := by push_cast; ring
  rw [← hPe.greenOperator_chartSobolevRealization_mem_range_iff hA h hkm,
    range_chartSobolevToLp_congr hc ψ hμ hψ hsucc _ (mul_nonneg (k + 1).cast_nonneg hm.le)]
  set G := LinearPMap.greenOperator _ hA h
  have hcomm : Commute (LinearPMap.negPow _ hA h s) G := by
    let : ContinuousFunctionalCalculus ℝ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) IsSelfAdjoint :=
      IsSelfAdjoint.instContinuousFunctionalCalculus (A := Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    rw [LinearPMap.negPow_def]
    exact (Commute.refl G).rpow_left (s : ℝ)
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  have hu : (G ^ (k + 1)) (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass ((P ^ k) u))) =
      G (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u)) := by
    rw [← chartSobolevRealization_toLp hμ hc ψ hψ (P ^ k) hkm
      (pow_mem_classicalPseudodifferentialOperators hP k)]
    exact greenOperator_pow_succ_chartSobolevRealization_pow hA h hP k _
  rw [← hcomm.apply_apply, ← hu, (hcomm.pow_right _).apply_apply]
  exact hPe.greenOperator_pow_mem_range_chartSobolevToLp hA h _ _

include hker hpos

/-- *The positive powers preserve smoothness.* On a compact manifold, let {lean}`P` be an elliptic
classical pseudodifferential operator of order $`m > 0` whose realization $`A` in $`L^2(M, \mu)` is
self-adjoint with compact resolvent and strictly positive. For every real $`s \ge 0` and every
smooth function {lean}`u`, $`A^s u` is the class of a smooth function. -/
theorem IsClassicalElliptic.exists_toLp_eq_posPow_chartSobolevRealization_toLp
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass v) =
        (chartSobolevRealization hμ hc ψ hψ P hm.le).posPow hA h s
          ⟨_, toLp_mem_domain_posPow_chartSobolevRealization hA h hpos
            (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)) hker s u⟩ := by
  refine (exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp hc ψ hμ hψ _).2 fun t ht ↦ ?_
  let τ : ℝ≥0 := ⟨t / m, div_nonneg ht hm.le⟩
  have hτ : (τ : ℝ) * m = t := div_mul_cancel₀ t hm.ne'
  rw [← range_chartSobolevToLp_congr hc ψ hμ hψ hτ (mul_nonneg τ.coe_nonneg hm.le) ht,
    ← hPe.negPow_chartSobolevRealization_mem_range_iff hA h hpos hker s τ,
    LinearPMap.negPow_posPow hpos hker]
  exact ⟨_, chartSobolevToLp_toChartSobolevSpace hc ψ hμ hψ _ u⟩

end Smooth

/-! ### Invertibility on the Sobolev scale -/

section Invertibility

variable (hc ψ hψ) (hPe : IsClassicalElliptic m P)

omit [MeasurableSpace M] [BorelSpace M] in
include hψ hPe in
/-- *Powers of an invertible elliptic operator are invertible on the Sobolev scale.* On a compact
manifold, let {lean}`P` be an elliptic classical pseudodifferential operator of order {lean}`m`
whose extension $`H^s(M) \to H^{s - m}(M)` is bijective for one real {lean}`s`. Then for every
$`k : \mathbb{N}` and every real {lean}`t` the extension of $`P^k` to $`H^t(M) \to H^{t - k m}(M)`
is bijective: it is the composite of the extensions of {lean}`P` to
$`H^{t - j m}(M) \to H^{t - (j + 1) m}(M)` for $`j < k`, each bijective
({name}`TauCeti.IsClassicalElliptic.chartSobolevExtension_bijective_of_bijective`). -/
theorem IsClassicalElliptic.chartSobolevExtension_pow_bijective_of_bijective {s : ℝ}
    (hPb : Function.Bijective (chartSobolevExtension hc ψ hc ψ P s (s - m))) (k : ℕ) (t : ℝ) :
    Function.Bijective (chartSobolevExtension hc ψ hc ψ (P ^ k) t (t - k * m)) := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  -- The target order is a variable so that it can be matched after each step.
  suffices key : ∀ (k : ℕ) (t r : ℝ), r = t - k * m →
      Function.Bijective (chartSobolevExtension hc ψ hc ψ (P ^ k) t r) from key k t _ rfl
  intro k
  induction k with
  | zero =>
    rintro t r hr
    obtain rfl : r = t := by simpa using hr
    have h1 : chartSobolevExtension hc ψ hc ψ (P ^ 0) r r = 1 := by
      rw [pow_zero, Module.End.one_eq_id]
      exact LinearMap.rangeClosureExtension_id_self
    rw [h1]
    exact Function.bijective_id
  | succ k ih =>
    rintro t r hr
    -- `P^{k + 1} = P^k ∘ P`, extended through `H^{t - m}(M)`.
    rw [pow_succ P k, Module.End.mul_eq_comp, ← chartSobolevExtension_comp_of_mem
      (pow_mem_classicalPseudodifferentialOperators hP k) hP hψ hψ le_rfl
      (by rw [hr]; push_cast; linarith)]
    exact (ih (t - m) r (by rw [hr]; push_cast; ring)).comp
      (hPe.chartSobolevExtension_bijective_of_bijective hP hψ hψ hPb t)

variable (hμ) (hm : 0 ≤ m)
  (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent)
  (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)

include hA h hker

/-- The extension of {lean}`P` to $`H^m(M) \to H^0(M)` is bijective when its realization $`A` in
$`L^2(M, \mu)` is self-adjoint with compact resolvent and injective: through
$`H^0(M) = L^2(M, \mu)`, its inverse is the Green operator $`G = A^{-1}`. -/
private theorem chartSobolevExtension_bijective_of_ker_eq_bot :
    Function.Bijective (chartSobolevExtension hc ψ hc ψ P m 0) := by
  -- The realization is the operator `ι x ↦ J₀ (P x)` on the common domain `H^m(M)`.
  have hdef := chartSobolevRealization_def hμ hc ψ hψ P hm
  have hinv := ContinuousLinearMap.isInvertible_of_ker_domainOperator_eq_bot (hdef ▸ hA)
    (hdef ▸ h) (hdef ▸ hker)
  exact ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).bijective.of_comp_iff' _).1
    (ContinuousLinearMap.isInvertible_iff_bijective.1 hinv)

include hPe in
/-- *$`P^k` is an isomorphism $`H^t(M) \to H^{t - k m}(M)`.* On a compact manifold, let {lean}`P` be
an elliptic classical pseudodifferential operator of order $`m \ge 0` whose realization $`A` in
$`L^2(M, \mu)`, with domain $`H^m(M)`, is self-adjoint with compact resolvent and injective. Then
for every $`k : \mathbb{N}` and every real {lean}`t` the extension of $`P^k` to
$`H^t(M) \to H^{t - k m}(M)` is bijective. No positivity is assumed. When $`A` is moreover positive,
the realization of $`P^k` with domain $`H^{k m}(M)` is the spectral power $`A^k`
({name}`TauCeti.IsClassicalElliptic.posPow_natCast_eq_chartSobolevRealization_pow`), defined as the
inverse of $`A^{-k}` ({name}`LinearPMap.posPow`, {name}`LinearPMap.negPow`). -/
theorem IsClassicalElliptic.chartSobolevExtension_pow_bijective (k : ℕ) (t : ℝ) :
    Function.Bijective (chartSobolevExtension hc ψ hc ψ (P ^ k) t (t - k * m)) :=
  hPe.chartSobolevExtension_pow_bijective_of_bijective hc ψ hψ (s := m)
    (by
      rw [sub_self]
      exact chartSobolevExtension_bijective_of_ker_eq_bot hμ hc ψ hψ hm hA h hker) k t

end Invertibility

/-! ### The powers on the whole Sobolev scale -/

section SobolevScale

variable (hm : 0 < m) (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm.le))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm.le).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ hc ψ hψ P hm.le u, (u : Lp ℂ 2 μ)⟫_ℂ)
  (hker : (chartSobolevRealization hμ hc ψ hψ P hm.le).ker = ⊥)
include hpos hker

namespace IsClassicalElliptic

/-- *$`A^{-s}` is an isomorphism $`H^t(M) \simeq H^{t + s m}(M)` for $`t \ge 0`.* On a compact
manifold, let {lean}`P` be an elliptic classical pseudodifferential operator of order $`m > 0` whose
realization $`A` in $`L^2(M, \mu)` is self-adjoint with compact resolvent and strictly positive. For
all real $`s \ge 0` and $`t \ge 0`, there is an isomorphism of Banach spaces
$`e : H^t(M) \simeq H^{t + s m}(M)` which, read in $`L^2(M, \mu)`, is the spectral power $`A^{-s}`.
This restates
{name}`IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp`
with $`t = (t / m) m`. -/
theorem exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp_of_nonneg
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    ∃ e : chartSobolevSpace hc ψ t ≃L[ℂ] chartSobolevSpace hc ψ (t + s * m), ∀ x,
      chartSobolevToLp μ hc ψ hμ hψ (add_nonneg ht (mul_nonneg s.coe_nonneg hm.le)) (e x) =
        (chartSobolevRealization hμ hc ψ hψ P hm.le).negPow hA h s
          (chartSobolevToLp μ hc ψ hμ hψ ht x) := by
  -- With `r = t / m`, `H^t(M)` is the image of `A^{-r}` and `H^{t + s m}(M)` that of
  -- `A^{-(s + r)} = A^{-s} A^{-r}`.
  set r : ℝ≥0 := ⟨t / m, div_nonneg ht hm.le⟩
  have hr : (r : ℝ) * m = t := div_mul_cancel₀ t hm.ne'
  -- The isomorphisms for `A^{-r}` and `A^{-(s + r)}` land in `H^{r m}(M)` and `H^{(s + r) m}(M)`,
  -- whose orders equal `t` and `t + s m` only propositionally, so generalize the orders.
  suffices key : ∀ a b : ℝ, (r : ℝ) * m = a → ((s + r : ℝ≥0) : ℝ) * m = b →
      ∀ (ha : 0 ≤ a) (hb : 0 ≤ b), ∃ e : chartSobolevSpace hc ψ a ≃L[ℂ] chartSobolevSpace hc ψ b,
        ∀ x, chartSobolevToLp μ hc ψ hμ hψ hb (e x) =
          (chartSobolevRealization hμ hc ψ hψ P hm.le).negPow hA h s
            (chartSobolevToLp μ hc ψ hμ hψ ha x) from
    key t (t + s * m) hr (by rw [NNReal.coe_add, add_mul, hr, add_comm]) ht _
  rintro a b rfl rfl _ _
  exact hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp hA h hpos hker
    s r

end IsClassicalElliptic

/-- *$`A^{-s}` is an isomorphism $`H^t(M) \simeq H^{t + s m}(M)` for every real {lean}`t`.* On a
compact manifold, let {lean}`P` be an elliptic classical pseudodifferential operator of order
$`m > 0` whose realization $`A` in $`L^2(M, \mu)` is self-adjoint with compact resolvent and
strictly positive. For all real $`s \ge 0` and every real {lean}`t`, including negative orders,
there is an isomorphism of Banach spaces $`e : H^t(M) \simeq H^{t + s m}(M)` extending the spectral
power $`A^{-s}` from smooth functions: if $`u` and $`v` are smooth and $`A^{-s} u = v`, then
$`e u = v`. Its uniqueness, and the inverse extending $`A^s`, are
{forward}`IsClassicalElliptic.existsUnique_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow`.
-/
theorem IsClassicalElliptic.exists_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0) (t : ℝ) :
    ∃ e : chartSobolevSpace hc ψ t ≃L[ℂ] chartSobolevSpace hc ψ (t + s * m),
      ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass v) =
            (chartSobolevRealization hμ hc ψ hψ P hm.le).negPow hA h s
              (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u)) →
          e (toChartSobolevSpace hc ψ t u) = toChartSobolevSpace hc ψ (t + s * m) v := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  -- With `t + k m ≥ 0`, `e` is `A^{-s} : H^{t + k m} ≃ H^{t + k m + s m}` conjugated by `P^k`.
  obtain ⟨k, hk⟩ := exists_nat_ge (-t / m)
  have hτ : 0 ≤ t + k * m := by linarith [(div_le_iff₀ hm).1 hk]
  obtain ⟨e₀, he₀⟩ :=
    hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp_of_nonneg hm hA h
      hpos hker s hτ
  -- The extensions of `P^k` from `H^a(M)` to `H^{a - k m}(M)` are isomorphisms.
  have hb (a r : ℝ) (har : a - k * m = r) :
      Function.Bijective (chartSobolevExtension hc ψ hc ψ (P ^ k) a r) := by
    subst har
    exact hPe.chartSobolevExtension_pow_bijective hμ hc ψ hψ hm.le hA h hker k a
  let B (a r : ℝ) (har : a - k * m = r) := ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.2 (hb a r har).1) (LinearMap.range_eq_top.2 (hb a r har).2)
  have hB (a r : ℝ) (har : a - k * m = r) (w : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      B a r har (toChartSobolevSpace hc ψ a w) = toChartSobolevSpace hc ψ r ((P ^ k) w) :=
    chartSobolevExtension_toChartSobolevSpace_of_mem
      (pow_mem_classicalPseudodifferentialOperators hP k) hψ har.ge w
  have h₁ : t + k * m - k * m = t := by ring
  have h₂ : t + k * m + s * m - k * m = t + s * m := by ring
  refine ⟨(B _ _ h₁).symm.trans (e₀.trans (B _ _ h₂)), fun u v huv ↦ ?_⟩
  -- `u = P^k w` for the smooth `w` with `w = A^{-k} u`, and `v = P^k w'` for the smooth `w'`
  -- with `w' = A^{-s} w`.
  obtain ⟨w, hw⟩ := hPe.exists_toLp_eq_negPow_chartSobolevRealization_toLp hm hA h k u
  obtain ⟨w', hw'⟩ := hPe.exists_toLp_eq_negPow_chartSobolevRealization_toLp hm hA h s w
  have hPw' : (P ^ k) w' = v :=
    pow_apply_eq_of_toLp_eq_negPow_natCast hA h hpos hP hker k <| hw'.trans <| by
      rw [hw, huv, (LinearPMap.commute_negPow_negPow hpos s k).apply_apply]
  have he₀w : e₀ (toChartSobolevSpace hc ψ (t + k * m) w) =
      toChartSobolevSpace hc ψ (t + k * m + s * m) w' :=
    chartSobolevToLp_injective hc ψ hμ hψ (add_nonneg hτ (mul_nonneg s.coe_nonneg hm.le)) <| by
      rw [he₀, chartSobolevToLp_toChartSobolevSpace, chartSobolevToLp_toChartSobolevSpace, hw']
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    ← pow_apply_eq_of_toLp_eq_negPow_natCast hA h hpos hP hker k hw,
    ← hB _ _ h₁, ContinuousLinearEquiv.symm_apply_apply, he₀w, hB _ _ h₂, hPw']

/-- *The isomorphism $`A^{-s} : H^t(M) \simeq H^{t + s m}(M)` is unique, with inverse $`A^s`.* On a
compact manifold, let {lean}`P` be an elliptic classical pseudodifferential operator of order
$`m > 0` whose realization $`A` in $`L^2(M, \mu)` is self-adjoint with compact resolvent and
strictly positive. For all real $`s \ge 0` and every real {lean}`t`, there is exactly one
isomorphism of Banach spaces $`e : H^t(M) \simeq H^{t + s m}(M)` extending the spectral power
$`A^{-s}` from smooth functions: if $`u` and $`v` are smooth and $`A^{-s} u = v`, then $`e u = v`.
Its inverse extends $`A^s` in the same way: if $`u` and $`v` are smooth and $`A^s u = v`, then
$`e^{-1} u = v`. -/
theorem
    IsClassicalElliptic.existsUnique_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0) (t : ℝ) :
    ∃! e : chartSobolevSpace hc ψ t ≃L[ℂ] chartSobolevSpace hc ψ (t + s * m),
      (∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass v) =
            (chartSobolevRealization hμ hc ψ hψ P hm.le).negPow hA h s
              (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u)) →
          e (toChartSobolevSpace hc ψ t u) = toChartSobolevSpace hc ψ (t + s * m) v) ∧
      ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        (chartSobolevRealization hμ hc ψ hψ P hm.le).posPow hA h s
            ⟨_, toLp_mem_domain_posPow_chartSobolevRealization hA h hpos
              (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)) hker s u⟩ =
          ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass v) →
        e.symm (toChartSobolevSpace hc ψ (t + s * m) u) = toChartSobolevSpace hc ψ t v := by
  obtain ⟨e, he⟩ :=
    hPe.exists_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow hm hA h hpos hker s t
  refine ⟨e, ⟨he, fun u v huv ↦ ?_⟩, ?_⟩
  · rw [ContinuousLinearEquiv.symm_apply_eq]
    exact (he v u ((LinearPMap.posPow_apply_eq_iff hpos hker s _ _).1 huv)).symm
  -- Two such isomorphisms agree on the dense smooth functions, whose images are smooth.
  rintro e' ⟨he', -⟩
  refine ContinuousLinearEquiv.coe_injective <| LinearMap.rangeClosure_ext _ fun u ↦ ?_
  obtain ⟨v, hv⟩ := hPe.exists_toLp_eq_negPow_chartSobolevRealization_toLp hm hA h s u
  exact (he' u v hv).trans (he u v hv).symm

end SobolevScale

/-! ### Negative powers from approximate resolvents -/

section ApproximateResolvent

variable {hm : 0 ≤ m}

variable (hμ hψ hm) in
/-- Let {lean}`P` be classical of order $`m \ge 0` with realization $`A`. A right parametrix
$`G : H^0(M) \to H^{s'}(M)` of $`P - z` with $`s' \ge m` and remainder $`V : H^0(M) \to H^{r'}(M)`,
$`r' \ge 0`, gives a right parametrix of $`A - z` in $`L^2(M, \mu)`. -/
theorem exists_mem_domain_chartSobolevRealization_sub_smul_eq_add
    (hP : P ∈ classicalPseudodifferentialOperators m) {s' r' : ℝ} (hms' : m ≤ s') (hr' : 0 ≤ r')
    {z : ℂ} {G : chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ s'}
    {V : chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ r'}
    (hGV : chartSobolevExtension hc ψ hc ψ P s' 0 ∘L G -
        z • (chartSobolevInclusion hc ψ (hm.trans hms') ∘L G) =
      1 + chartSobolevInclusion hc ψ hr' ∘L V) (f : Lp ℂ 2 μ) :
    ∃ hf : chartSobolevToLp μ hc ψ hμ hψ (hm.trans hms')
        (G ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm f)) ∈
          (chartSobolevRealization hμ hc ψ hψ P hm).domain,
      chartSobolevRealization hμ hc ψ hψ P hm ⟨_, hf⟩ - z • chartSobolevToLp μ hc ψ hμ hψ
          (hm.trans hms') (G ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm f)) =
        f + chartSobolevToLp μ hc ψ hμ hψ hr'
          (V ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm f)) := by
  set x := (chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm f
  have hy : chartSobolevToLp μ hc ψ hμ hψ hm (chartSobolevInclusion hc ψ hms' (G x)) =
      chartSobolevToLp μ hc ψ hμ hψ (hm.trans hms') (G x) :=
    chartSobolevToLp_chartSobolevInclusion hc ψ hμ hψ hm hms' _
  refine ⟨hy ▸ chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ P hm _, ?_⟩
  rw [chartSobolevRealization_apply hμ hc ψ hψ P hm hy]
  have hext := congrArg (fun L ↦ L (G x))
    (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem
      (c' := c) (hc' := hc) (φ := ψ) (s := m) (t := 0) (s' := s') (t' := 0) hP hψ hms' le_rfl
      (by simp) (by linarith))
  have hx := congrArg (fun L ↦ L x) hGV
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    one_apply_eq_self, chartSobolevInclusion_self] at hx hext
  rw [hext, eq_add_of_sub_eq hx]
  simp only [chartSobolevToLp_apply, map_add, map_smul, x,
    ContinuousLinearEquiv.apply_symm_apply]
  abel

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
variable (hψ hm) in
include hψ in
/-- *Continuity of the remainders.* Let {lean}`P` be classical of order $`m \ge 0` and
$`G z : H^0(M) \to H^{s'}(M)`, $`s' \ge m`, right parametrices of $`P - z` with remainders
$`V z : H^0(M) \to H^{r'}(M)`, $`r' \ge 0`, bounded uniformly in $`z \in \Lambda`. If the $`G z`,
followed by an inclusion into $`H^{\rho}(M)` with $`\rho \le s'`, depend continuously on
$`z \in \Lambda`, then the remainders depend continuously on $`z \in \Lambda` as operators into
$`H^{\sigma'}(M)` for every $`\sigma' < r'`. -/
theorem continuousOn_chartSobolevInclusion_comp_of_sub_smul_eq_add
    (hP : P ∈ classicalPseudodifferentialOperators m) {s' r' ρ σ' : ℝ} (hms' : m ≤ s')
    (hr' : 0 ≤ r') (hρs' : ρ ≤ s') (hσr' : σ' < r')
    {Λ : Set ℂ} {G : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ s'}
    {V : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ r'}
    (hGV : ∀ z ∈ Λ, chartSobolevExtension hc ψ hc ψ P s' 0 ∘L G z -
        z • (chartSobolevInclusion hc ψ (hm.trans hms') ∘L G z) =
      1 + chartSobolevInclusion hc ψ hr' ∘L V z) {C : ℝ} (hV : ∀ z ∈ Λ, ‖V z‖ ≤ C)
    (hG : ContinuousOn (fun z ↦ chartSobolevInclusion hc ψ hρs' ∘L G z) Λ) :
    ContinuousOn (fun z ↦ chartSobolevInclusion hc ψ hσr'.le ∘L V z) Λ := by
  -- At order `a` both terms of the parametrix identity depend continuously on `z`.
  -- Ehrling's inequality lifts this continuity to any order strictly below `r'`.
  let a := min σ' (min 0 (ρ - m))
  have haσ : a ≤ σ' := min_le_left _ _
  have ha0 : a ≤ 0 := (min_le_right _ _).trans (min_le_left _ _)
  have ham : a ≤ ρ - m := (min_le_right _ _).trans (min_le_right _ _)
  have haρ := ham.trans (sub_le_self ρ hm)
  refine (isCompactOperator_chartSobolevInclusion hc ψ hσr').continuousOn_comp_of_continuousOn_comp
    (chartSobolevInclusion_injective hc ψ haσ) hV ?_
  refine ContinuousOn.congr ((((continuousOn_const (c := chartSobolevExtension hc ψ hc ψ P ρ
    a)).clm_comp hG).sub (continuousOn_id.smul ((continuousOn_const
      (c := chartSobolevInclusion hc ψ haρ)).clm_comp hG))).sub
        (continuousOn_const (c := chartSobolevInclusion hc ψ ha0))) fun z hz ↦ ?_
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx := congrArg (fun L ↦ chartSobolevInclusion hc ψ ha0 (L x)) (hGV z hz)
  have hext := congrArg (fun L ↦ L (G z x))
    (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem
      (c' := c) (hc' := hc) (φ := ψ) (s := ρ) (t := a) (s' := s') (t' := 0) hP hψ
      hρs' ha0 ham (sub_nonneg.2 hms'))
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    one_apply_eq_self, map_sub, map_smul, map_add,
    chartSobolevInclusion_chartSobolevInclusion_apply, Pi.sub_apply, Pi.smul_apply',
    id] at hx hext ⊢
  rw [hext, sub_eq_iff_eq_add.1 hx]
  abel

variable (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ hc ψ hψ P hm u, (u : Lp ℂ 2 μ)⟫_ℂ)
  (hPe : IsClassicalElliptic m P)
  (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)

include hpos hPe hker

/-- *Negative powers from approximate resolvents with Sobolev remainders.* Let {lean}`P` be elliptic
of order $`m \ge 0`, with a strictly positive self-adjoint realization $`A` in $`L^2(M, \mu)` that
has compact resolvent, and let $`0 < \sigma < 1` and $`s \ge 0` real. Suppose that for every
$`t > 0` the bounded operator $`B(t)` on $`L^2(M, \mu)` inverts $`A + t` up to a remainder gaining
$`s m` orders: $`B(t)` takes its values in $`H^m(M)` and

$`(A + t) B(t) f = f + R(t) f`

with $`R t : L^2(M, \mu) \to H^{s m}(M)` bounded, a.e. strongly measurable and essentially bounded
in $`t > 0`. Then $`A^{-\sigma}` is Balakrishnan's integral of the approximate resolvents up to an
operator with values in $`H^{s m}(M)`: there is a bounded $`S : L^2(M, \mu) \to H^{s m}(M)` with

$`A^{-\sigma} = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} B(t) \, dt - S`.

For a resolvent parametrix $`B(t)`, built from symbols depending on the spectral parameter, this
describes $`A^{-\sigma}` by the integral of the parametrix modulo a bounded operator
$`L^2(M, \mu) \to H^{s m}(M)`. -/
theorem IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_integral_sub
    (s : ℝ≥0) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) {B : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {R : ℝ → Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m)}
    (hBR : ∀ t > 0, ∀ f, ∃ hf : B t f ∈ (chartSobolevRealization hμ hc ψ hψ P hm).domain,
      chartSobolevRealization hμ hc ψ hψ P hm ⟨B t f, hf⟩ + (t : ℂ) • B t f =
        f + chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) (R t f))
    (hRm : AEStronglyMeasurable R (volume.restrict (Ioi 0))) {C : ℝ}
    (hRC : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖R t‖ ≤ C) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m),
      (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h σ =
        (Real.sin (Real.pi * σ) / Real.pi) • (∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) • B t) -
          (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm)).comp S := by
  -- `A^{-s} = ι e` for the inclusion `ι : H^{s m}(M) → L²(M, μ)` and an isomorphism `e`.
  obtain ⟨e, he⟩ := hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker s
  exact LinearPMap.exists_negPow_eq_integral_sub_comp_of_negPow_eq hpos hker s hσ hσ1 _ e he hBR
    hRm hRC

/-- *Negative powers from parametrices on the Sobolev scale for large spectral parameters.* Let
{lean}`P` be elliptic of order $`m \ge 0` with strictly positive self-adjoint realization $`A` in
$`L^2(M, \mu)` and compact resolvent. Fix $`s \ge 0`. Let $`G z : H^0(M) \to H^{s'}(M)` with
$`s' \ge m` be right parametrices of $`P - z` with remainders $`V z : H^0(M) \to H^{r'}(M)` for
$`z \in \Lambda`, where {lean}`Λ` contains the half-line {lean}`{-t | t > T}` for some $`T \ge 0`.
Assume the remainders are uniformly bounded and the parametrices continuous in $`z` as operators
into some $`H^{\rho}(M)`, $`\rho \le s'`. For $`0 < \sigma < 1`, $`s m < r'` and natural $`K \ge s`,
there is a bounded operator $`S : L^2(M, \mu) \to H^{s m}(M)` such that, reading the parametrices
and $`S` in $`L^2(M, \mu)`,

$`A^{-\sigma} = \frac{\sin(\pi \sigma)}{\pi} \left(\int_{t > T} t^{-\sigma} G(-t) \, dt + \sum_{k < K} c_k A^{-(k + 1)}\right) - S`,

where $`c_k = (-1)^k T^{k + 1 - \sigma} / (k + 1 - \sigma)`.

Such parametrices come from symbols that are elliptic with parameter only for large spectral
parameters, as the weakly parametric resolvent parametrices of a positive elliptic operator of
any order are. For $`T = 0` the integer powers drop out
({forward}`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`). -/
theorem IsClassicalElliptic.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add
    (s : ℝ≥0) {K : ℕ} (hsK : s ≤ K)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) {T : ℝ} (hT : 0 ≤ T) {s' r' ρ : ℝ} (hms' : m ≤ s')
    (hρs' : ρ ≤ s') (hsr' : s * m < r') {Λ : Set ℂ}
    (hΛ : ∀ t : ℝ, T < t → -(t : ℂ) ∈ Λ)
    {G : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ s'}
    {V : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ r'}
    (hGV : ∀ z ∈ Λ, chartSobolevExtension hc ψ hc ψ P s' 0 ∘L G z -
        z • (chartSobolevInclusion hc ψ (hm.trans hms') ∘L G z) =
      1 + chartSobolevInclusion hc ψ ((mul_nonneg s.coe_nonneg hm).trans hsr'.le) ∘L V z)
    {C : ℝ} (hV : ∀ z ∈ Λ, ‖V z‖ ≤ C)
    (hG : ContinuousOn (fun z ↦ chartSobolevInclusion hc ψ hρs' ∘L G z) Λ) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m),
      (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h σ =
        (Real.sin (Real.pi * σ) / Real.pi) • ((∫ t in Ioi T, t ^ (-(σ : ℝ)) •
          (chartSobolevToLp μ hc ψ hμ hψ (hm.trans hms') ∘L G (-t) ∘L
            ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm : Lp ℂ 2 μ →L[ℂ] _))) +
          ∑ k ∈ Finset.range K, ((-1) ^ k * T ^ ((k : ℝ) + 1 - σ) / ((k : ℝ) + 1 - σ)) •
            (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h (k + 1)) -
          chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) ∘L S := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  have hr' := (mul_nonneg s.coe_nonneg hm).trans hsr'.le
  set e₀ := chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ
  have hsr : (s : ℝ) * m ≤ r' := hsr'.le
  -- The remainders `R t`, read in `L²(M, μ)` and in `H^{s m}(M)`.
  set R : ℝ → Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m) := fun t ↦
    chartSobolevInclusion hc ψ hsr ∘L V (-t) ∘L (e₀.symm : Lp ℂ 2 μ →L[ℂ] _)
  obtain ⟨e, he⟩ := hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker s
  have hRc : ContinuousOn R (Ioi T) := by
    have hV' := continuousOn_chartSobolevInclusion_comp_of_sub_smul_eq_add hψ hm hP hms' hr'
      hρs' hsr' hGV hV hG
    exact ((hV'.comp (by fun_prop : Continuous fun t : ℝ ↦ -(t : ℂ)).continuousOn
      fun t ht ↦ hΛ t ht).clm_comp continuousOn_const).congr fun t _ ↦
        (ContinuousLinearMap.comp_assoc _ _ _).symm
  refine LinearPMap.exists_negPow_eq_integral_Ioi_add_sum_sub_comp_of_continuousOn hpos hker s
    hsK hσ hσ1 hT _ e he (R := R) (fun t ht f ↦ ?_) hRc (C := ‖chartSobolevInclusion hc ψ hsr‖ *
      (C * ‖(e₀.symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ 0)‖)) fun t ht ↦ ?_
  · obtain ⟨hf, hBf⟩ := exists_mem_domain_chartSobolevRealization_sub_smul_eq_add hμ hψ hm hP hms'
      hr' (hGV (-t) (hΛ t ht)) f
    refine ⟨hf, ?_⟩
    rw [neg_smul, sub_neg_eq_add,
      ← chartSobolevToLp_chartSobolevInclusion hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) hsr] at hBf
    exact hBf
  · calc _ ≤ ‖chartSobolevInclusion hc ψ hsr‖ *
          (‖V (-t)‖ * ‖(e₀.symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ 0)‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ _ := by gcongr; exact hV _ (hΛ t ht)

/-- *Negative powers from parametrices on the Sobolev scale.* Let {lean}`P` be elliptic of order
$`m \ge 0` with strictly positive self-adjoint realization $`A` in $`L^2(M, \mu)` and compact
resolvent. Fix $`s \ge 0`. Let $`G z : H^0(M) \to H^{s'}(M)` with $`s' \ge m` be right parametrices
of $`P - z` with remainders $`V z : H^0(M) \to H^{r'}(M)` for $`z \in \Lambda`, where {lean}`Λ`
contains every $`-t` with $`t > 0`. Assume the remainders are uniformly bounded and the parametrices
continuous in $`z` as operators into some $`H^{\rho}(M)`, $`\rho \le s'`. Then for $`0 < \sigma < 1`
and $`s m < r'`, the negative power $`A^{-\sigma}` is Balakrishnan's integral of $`G(-t)`, read in
$`L^2(M, \mu)`, up to a bounded operator $`L^2(M, \mu) \to H^{s m}(M)`. -/
theorem IsClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add
    (s : ℝ≥0) {σ : ℝ≥0}
    (hσ : 0 < σ) (hσ1 : σ < 1) {s' r' ρ : ℝ} (hms' : m ≤ s')
    (hρs' : ρ ≤ s') (hsr' : s * m < r') {Λ : Set ℂ} (hΛ : ∀ t : ℝ, 0 < t → -(t : ℂ) ∈ Λ)
    {G : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ s'}
    {V : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ r'}
    (hGV : ∀ z ∈ Λ, chartSobolevExtension hc ψ hc ψ P s' 0 ∘L G z -
        z • (chartSobolevInclusion hc ψ (hm.trans hms') ∘L G z) =
      1 + chartSobolevInclusion hc ψ ((mul_nonneg s.coe_nonneg hm).trans hsr'.le) ∘L V z)
    {C : ℝ} (hV : ∀ z ∈ Λ, ‖V z‖ ≤ C)
    (hG : ContinuousOn (fun z ↦ chartSobolevInclusion hc ψ hρs' ∘L G z) Λ) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m),
      (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h σ =
        (Real.sin (Real.pi * σ) / Real.pi) • (∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) •
          (chartSobolevToLp μ hc ψ hμ hψ (hm.trans hms') ∘L G (-t) ∘L
            ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm : Lp ℂ 2 μ →L[ℂ] _))) -
          chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) ∘L S := by
  obtain ⟨S, hS⟩ := hPe.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add hA h hpos
    hker s (Nat.le_ceil s) hσ hσ1 le_rfl hms' hρs' hsr' hΛ hGV hV hG
  refine ⟨S, hS.trans ?_⟩
  -- For `T = 0` the integer powers drop out.
  congr 2
  exact add_eq_left.2 (LinearPMap.sum_range_zero_rpow_smul_negPow_eq_zero ⌈s⌉₊
    (NNReal.coe_lt_one.2 hσ1))

omit hPe in
include hA h in
/-- *Balakrishnan's integrand of parametrices is integrable.* Let {lean}`P` be classical of order
$`m \ge 0` with strictly positive self-adjoint realization $`A` in $`L^2(M, \mu)` and compact
resolvent. Let $`G z : H^0(M) \to H^{s'}(M)` with $`s' \ge m` be right parametrices of $`P - z` with
remainders $`V z : H^0(M) \to H^{r'}(M)`, $`r' > 0`, for $`z \in \Lambda`, where {lean}`Λ` contains
every $`-t` with $`t > 0`. Assume the remainders are uniformly bounded and the parametrices
continuous in $`z` as operators into some $`H^{\rho}(M)`, $`\rho \le s'`. Then for $`0 < \sigma < 1`
the integrand $`t \mapsto t^{-\sigma} G(-t)`, read in $`L^2(M, \mu)`, is integrable on
$`(0, \infty)` in operator norm, like $`t \mapsto t^{-\sigma} (A + t)^{-1}`. This is the integrand
of {name}`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`. -/
theorem integrableOn_rpow_smul_of_sub_smul_eq_add
    (hP : P ∈ classicalPseudodifferentialOperators m) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    {s' r' ρ : ℝ} (hms' : m ≤ s') (hρs' : ρ ≤ s') (hr' : 0 < r') {Λ : Set ℂ}
    (hΛ : ∀ t : ℝ, 0 < t → -(t : ℂ) ∈ Λ)
    {G : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ s'}
    {V : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ r'}
    (hGV : ∀ z ∈ Λ, chartSobolevExtension hc ψ hc ψ P s' 0 ∘L G z -
        z • (chartSobolevInclusion hc ψ (hm.trans hms') ∘L G z) =
      1 + chartSobolevInclusion hc ψ hr'.le ∘L V z)
    {C : ℝ} (hV : ∀ z ∈ Λ, ‖V z‖ ≤ C)
    (hG : ContinuousOn (fun z ↦ chartSobolevInclusion hc ψ hρs' ∘L G z) Λ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-σ) • (chartSobolevToLp μ hc ψ hμ hψ (hm.trans hms') ∘L
      G (-t) ∘L ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm : Lp ℂ 2 μ →L[ℂ] _)))
      (Ioi 0) := by
  set e₀ := chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ
  -- The remainders `R t`, read in `L²(M, μ)`, depend continuously on `t > 0`.
  set R : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun t ↦
    chartSobolevToLp μ hc ψ hμ hψ hr'.le ∘L V (-t) ∘L (e₀.symm : Lp ℂ 2 μ →L[ℂ] _)
  have hRc : ContinuousOn R (Ioi 0) := by
    have hV' := continuousOn_chartSobolevInclusion_comp_of_sub_smul_eq_add hψ hm hP hms' hr'.le
      hρs' hr' hGV hV hG
    refine ((continuousOn_const (c := (e₀ : chartSobolevSpace hc ψ 0 →L[ℂ] Lp ℂ 2 μ))).clm_comp
      ((hV'.comp (by fun_prop : Continuous fun t : ℝ ↦ -(t : ℂ)).continuousOn
        fun t ht ↦ hΛ t ht).clm_comp (continuousOn_const
          (c := (e₀.symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ 0))))).congr fun t _ ↦
        ContinuousLinearMap.ext fun f ↦ ?_
    simp only [R, e₀, ContinuousLinearMap.comp_apply, Function.comp_apply, chartSobolevToLp_apply,
      ContinuousLinearEquiv.coe_coe]
  refine LinearPMap.integrableOn_rpow_neg_smul_of_apply_add_smul_eq hA h hpos hker hσ hσ1
    (R := R) (fun t ht f ↦ ?_) (hRc.aestronglyMeasurable measurableSet_Ioi)
    (C := ‖chartSobolevToLp μ hc ψ hμ hψ hr'.le‖ *
      (C * ‖(e₀.symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ 0)‖))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  · -- `G(-t)` is a right parametrix of `A + t` in `L²(M, μ)` with remainder `R t`.
    obtain ⟨hf, hBf⟩ := exists_mem_domain_chartSobolevRealization_sub_smul_eq_add hμ hψ hm hP hms'
      hr'.le (hGV (-t) (hΛ t ht)) f
    rw [neg_smul, sub_neg_eq_add] at hBf
    exact ⟨hf, hBf⟩
  · calc ‖R t‖ ≤ ‖chartSobolevToLp μ hc ψ hμ hψ hr'.le‖ *
          (‖V (-t)‖ * ‖(e₀.symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ 0)‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ _ := by gcongr; exact hV _ (hΛ t ht)

end ApproximateResolvent

end TauCeti
