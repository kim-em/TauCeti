/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.SingularSupport
public import TauCeti.Analysis.Pseudodifferential.CharacteristicSet
public import TauCeti.Analysis.Pseudodifferential.Microlocality
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Adjoint
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Distribution
public import TauCeti.Analysis.Pseudodifferential.TemperedDistribution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Closure
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.Analysis.Pseudodifferential.Microlocal
import TauCeti.Analysis.Pseudodifferential.ProperSupport.EllipticRegularity
import TauCeti.Analysis.Pseudodifferential.ProperSupport.LocalSobolev
import TauCeti.Topology.MetricSpace.Thickening
import scripts.DocRoles

set_option doc.verso true

/-!
# Microlocality and elliptic regularity of properly supported pseudodifferential operators

Let $`a` be a scalar symbol on $`\mathbb{R}^n` whose quantization has kernel supported within
distance $`R` of the diagonal ({name}`TauCeti.Symbol.HasNearDiagonalKernel` for $`a` and $`R`),
acting on all distributions $`T \in \mathcal{D}'(\mathbb{R}^n)` by transposition
({name}`TauCeti.Symbol.quantizeDistribution`). No compact spatial support and no estimate uniform in
the position is assumed. This file proves that such an operator does not enlarge the wave front set,

$`\operatorname{WF}(\operatorname{Op}(a) T) \subseteq \operatorname{WF}(T)`

({forward}`TauCeti.Symbol.waveFrontSet_quantizeDistribution_subset`), and hence not the singular
support either ({forward}`TauCeti.Symbol.singularSupport_quantizeDistribution_subset`). For symbols
with compact spatial support acting on a Bessel-potential space $`H^t` this is
{name}`TauCeti.Symbol.waveFrontSet_toDistribution_quantizeSobolev_subset`; the point here is that
$`T` is an arbitrary distribution, with no global Sobolev regularity, and that the symbol is only
properly supported.

The same holds on the Sobolev scale, where $`\operatorname{Op}(a)` loses $`m` orders of microlocal
regularity: if $`T` is microlocally $`H^s` at $`(x, \xi)`, then $`\operatorname{Op}(a) T` is
microlocally $`H^{s - m}` there
({forward}`TauCeti.Symbol.isMicrolocallySobolevAt_quantizeDistribution`), so

$`\operatorname{WF}_{s - m}(\operatorname{Op}(a) T) \subseteq \operatorname{WF}_s(T)` and
$`\operatorname{singsupp}_{s - m}(\operatorname{Op}(a) T) \subseteq \operatorname{singsupp}_s(T)`

({forward}`TauCeti.Symbol.sobolevWaveFrontSet_quantizeDistribution_subset`,
{forward}`TauCeti.Symbol.sobolevSingularSupport_quantizeDistribution_subset`). For symbols with
compact spatial support acting on $`H^t` this is
{name}`TauCeti.Symbol.HasCompactSpatialSupport.sobolevWaveFrontSet_toDistribution_quantizeSobolev_subset`.
Unlike {name}`TauCeti.Symbol.sobolevSingularSupport_quantizeDistribution_subset_cthickening`, the
$`H^{s - m}` singular support of $`\operatorname{Op}(a) T` lies in the $`H^s` singular support of
$`T` itself, not only in its closed $`R`-neighbourhood.

Conversely, properly supported elliptic operators of order $`0` detect the covectors at which a
distribution is smooth. If $`(x_0, \xi_0) \notin \operatorname{WF}(T)`, then for every
$`\varepsilon > 0` some symbol $`c` of order $`0` whose quantization has kernel supported within
distance $`\varepsilon` of the diagonal is not characteristic at $`(x_0, \xi_0)` and makes
$`\operatorname{Op}(c) T` smooth
({forward}`TauCeti.Symbol.exists_notMem_characteristicSet_and_waveFrontSet_quantizeDistribution_eq_empty`).
With microlocal elliptic regularity this identifies the Fourier-decay definition of the wave front
set with the definition by elliptic test operators,

$`\operatorname{WF}(T) = \bigcap \{\operatorname{Char}(c) \mid c \text{ of order } 0 \text{ properly supported}, \operatorname{Op}(c) T \text{ smooth}\}`

({forward}`TauCeti.Symbol.waveFrontSet_eq_iInter_characteristicSet`), for every distribution $`T`,
with no Sobolev regularity or compact support assumed. For $`T` in a Bessel-potential space $`H^t`
and test symbols with compact spatial support this is
{name}`TauCeti.Symbol.waveFrontSet_toDistribution_eq_iInter_characteristicSet`.

For *systems*, symbols $`a` with values in continuous $`\mathbb{C}`-linear maps from $`V` to $`W`
for finite-dimensional complex inner product spaces $`V` and $`W`, acting on $`V`-valued
distributions, microlocality and microlocal elliptic regularity hold for the wave front set of
vector-valued distributions, the union of the wave front sets of the components
({name}`Distribution.vectorWaveFrontSet`):

$`\operatorname{WF}(\operatorname{Op}(a) T) \subseteq \operatorname{WF}(T) \subseteq \operatorname{WF}(\operatorname{Op}(a) T) \cup \operatorname{Char}(a)`

({forward}`TauCeti.Symbol.vectorWaveFrontSet_quantizeDistribution_subset`,
{forward}`TauCeti.Symbol.vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet`);
up to a smoothing symbol, $`\operatorname{WF}(\operatorname{Op}(a) T)` lies in the conic support of
the symbol
({forward}`TauCeti.Symbol.vectorWaveFrontSet_quantizeDistribution_subset_prod_of_isSmoothing_sub`);
and on the Sobolev scale, for the $`H^s` wave front sets of vector-valued distributions
({name}`Distribution.vectorSobolevWaveFrontSet`),

$`\operatorname{WF}_{s - m}(\operatorname{Op}(a) T) \subseteq \operatorname{WF}_s(T)` and
$`\operatorname{WF}_{s + m}(T) \subseteq \operatorname{WF}_s(\operatorname{Op}(a) T) \cup \operatorname{Char}(a)`

({forward}`TauCeti.Symbol.vectorSobolevWaveFrontSet_quantizeDistribution_subset`,
{forward}`TauCeti.Symbol.vectorSobolevWaveFrontSet_subset_quantizeDistribution_union_characteristicSet`).
Projecting the first inclusion, $`\operatorname{Op}(a) T` is $`H^{s - m}` near every point near
which $`T` is $`H^s`
({forward}`TauCeti.Symbol.vectorSobolevSingularSupport_quantizeDistribution_subset`). In a local
frame this is how a properly supported operator between vector bundles acts on distributional
sections in a chart. Elliptic test operators detect the wave front set of systems too:
$`\operatorname{WF}(T) = \bigcap \operatorname{Char}(c)` over the properly supported $`c` of order
$`0` with values in continuous $`\mathbb{C}`-linear maps from $`V` to $`V` for which
$`\operatorname{Op}(c) T` is smooth
({forward}`TauCeti.Symbol.vectorWaveFrontSet_eq_iInter_characteristicSet`). Here one test symbol
$`c` serves for every distribution: $`\operatorname{WF}(\operatorname{Op}(c) T)` lies in a given
conic region for every $`T`
({forward}`TauCeti.Symbol.exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_subset`),
so $`\operatorname{Op}(c) T` is smooth for every $`T` smooth on that region
({forward}`TauCeti.Symbol.exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_eq_empty`),
as is needed to read one operator in all frame components at once.

## Proof

The reduction to the Sobolev statement is by localization in the input and in the symbol.

* *Localizing the symbol.* For a test function $`\chi`, the cut-off distribution $`\chi T` is the
  tempered distribution $`\operatorname{cutoffTempered}(T, \chi)`, supported in
  $`\operatorname{tsupport}(\chi) \subseteq U` for an open set $`U`. If $`\psi = 1` on the closed
  $`R`-neighbourhood of $`U`, then $`\operatorname{Op}(a)` and the quantization of $`\psi a`, a
  symbol with compact spatial support, agree on the test functions supported in $`U`. By duality
  their transposes agree on $`U`, so $`\operatorname{Op}(a) (\chi T)` is the tempered quantization
  of $`\psi a` applied to $`\chi T`
  ({forward}`TauCeti.Symbol.quantizeDistribution_toDistribution_cutoffTempered`).
* *Localizing the input.* Take $`\chi = 1` on a ball around $`x_0` of radius larger than $`R`. Then
  $`T - \chi T` vanishes on that ball, and by proper support $`\operatorname{Op}(a) (T - \chi T)`
  vanishes near $`x_0` ({name}`TauCeti.Symbol.dsupport_quantizeDistribution_subset`). Since
  $`\chi T` lies in some $`H^t` ({name}`Distribution.exists_memSobolev_cutoffTempered`), the Sobolev
  statement applies to $`\operatorname{Op}(a) (\chi T)`, and $`\chi T` agrees with $`T` near $`x_0`.

The $`H^s` order shift is proved by the same two localizations, from
{name}`TauCeti.Symbol.HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_quantizeSobolev`.

Conversely, an elliptic operator gains back these $`m` orders: if $`a` is elliptic in a conic
neighbourhood of $`(x, \xi)` and $`\operatorname{Op}(a) T` is microlocally $`H^s` at $`(x, \xi)`,
then $`T` is microlocally $`H^{s + m}` there
({forward}`Distribution.IsMicrolocallySobolevAt.of_quantizeDistribution`). The same two
localizations reduce this to microlocal elliptic regularity on $`H^t`,
{name}`TauCeti.Symbol.HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev`,
for the cut-off symbol $`\psi a`, which agrees with $`a` near $`x`. Letting $`s` vary gives the
$`C^{\infty}` statement
$`\operatorname{WF}(T) \subseteq \operatorname{WF}(\operatorname{Op}(a) T) \cup \operatorname{Char}(a)`,
and for symbols elliptic everywhere the wave front set and every $`H^s` wave front set are preserved
up to the shift by $`m`.

## Main results

* {forward}`TauCeti.Symbol.quantizeDistribution_toDistribution_cutoffTempered`: on a cut-off
  distribution, $`\operatorname{Op}(a)` is the tempered quantization of a cut-off symbol with
  compact spatial support.
* {forward}`TauCeti.Symbol.waveFrontSet_quantizeDistribution_subset`: *microlocality*,
  $`\operatorname{WF}(\operatorname{Op}(a) T) \subseteq \operatorname{WF}(T)` for every distribution
  $`T`.
* {forward}`TauCeti.Symbol.singularSupport_quantizeDistribution_subset`: *pseudolocality*,
  $`\operatorname{singsupp}(\operatorname{Op}(a) T) \subseteq \operatorname{singsupp}(T)`.
* {forward}`TauCeti.Symbol.quantizeDistribution_of_forall_cutoffTempered`: a local property,
  additive and true at smooth points, holds for $`\operatorname{Op}(a) T` near $`x` once it holds
  for every $`\operatorname{Op}(a) (\chi T)` with $`\chi` supported near $`x`.
* {forward}`TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySmoothAt`:
  for a distribution $`T`, the transpose
  $`\varphi \mapsto T (\operatorname{Re} (\operatorname{Op}(a) \varphi))` is a distribution which is
  microlocally smooth wherever $`T` is. This is how operators between bundles act on the components
  of a distribution in a chart and a frame.
* {forward}`TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_imp`: that
  transpose inherits every regularity property which the quantizations of order $`m` map and complex
  conjugation preserves.
* {forward}`TauCeti.Symbol.waveFrontSet_eq_empty_of_forall_apply_eq_re_quantizeTestFunctionCLM`: for
  a smoothing symbol $`a`, that transpose has empty wave front set.
* {forward}`TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySobolevAt`:
  the same transpose is microlocally $`H^{s - m}` wherever $`T` is microlocally $`H^s`.
* {forward}`TauCeti.Symbol.isMicrolocallySobolevAt_quantizeDistribution`: if $`T` is microlocally
  $`H^s` at $`(x, \xi)`, then $`\operatorname{Op}(a) T` is microlocally $`H^{s - m}` there.
* {forward}`TauCeti.Symbol.sobolevWaveFrontSet_quantizeDistribution_subset`: *the order shift of the
  $`H^s` wave front set*,
  $`\operatorname{WF}_{s - m}(\operatorname{Op}(a) T) \subseteq \operatorname{WF}_s(T)`.
* {forward}`TauCeti.Symbol.sobolevSingularSupport_quantizeDistribution_subset`:
  $`\operatorname{singsupp}_{s - m}(\operatorname{Op}(a) T) \subseteq \operatorname{singsupp}_s(T)`.
* {forward}`Distribution.IsMicrolocallySobolevAt.of_quantizeDistribution`: *microlocal elliptic
  regularity*, if $`\operatorname{Op}(a) T` is microlocally $`H^s` at $`(x, \xi)` and $`a` is
  elliptic in a conic neighbourhood of $`(x, \xi)`, then $`T` is microlocally $`H^{s + m}` there.
* {forward}`Distribution.IsMicrolocallySmoothAt.of_quantizeDistribution`: the same for microlocal
  smoothness,
  $`\operatorname{WF}(T) \subseteq \operatorname{WF}(\operatorname{Op}(a) T) \cup \operatorname{Char}(a)`.
* {forward}`TauCeti.Symbol.sobolevWaveFrontSet_quantizeDistribution_of_forall_isEllipticOn`,
  {forward}`TauCeti.Symbol.waveFrontSet_quantizeDistribution_of_forall_isEllipticOn`: for $`a`
  elliptic near every position,
  $`\operatorname{WF}_s(\operatorname{Op}(a) T) = \operatorname{WF}_{s + m}(T)` and
  $`\operatorname{WF}(\operatorname{Op}(a) T) = \operatorname{WF}(T)`.
* {forward}`TauCeti.Symbol.IsEllipticAbove.sobolevWaveFrontSet_quantizeDistribution`,
  {forward}`TauCeti.ClassicalSymbol.IsElliptic.sobolevWaveFrontSet_quantizeDistribution`: for
  elliptic $`a`, $`\operatorname{WF}_s(\operatorname{Op}(a) T) = \operatorname{WF}_{s + m}(T)`.
* {forward}`TauCeti.Symbol.IsEllipticAbove.waveFrontSet_quantizeDistribution`,
  {forward}`TauCeti.ClassicalSymbol.IsElliptic.waveFrontSet_quantizeDistribution`: for elliptic
  $`a`, $`\operatorname{WF}(\operatorname{Op}(a) T) = \operatorname{WF}(T)`.
* {forward}`TauCeti.Symbol.notMem_waveFrontSet_quantizeDistribution_of_isSmoothing_sub`:
  $`\operatorname{Op}(a) T` is microlocally smooth where $`a` agrees, up to a smoothing symbol, with
  a symbol vanishing conically.
* {forward}`TauCeti.Symbol.exists_notMem_characteristicSet_and_waveFrontSet_quantizeDistribution_eq_empty`:
  *elliptic test operators detect regular covectors* of an arbitrary distribution.
* {forward}`TauCeti.Symbol.notMem_waveFrontSet_iff_exists_quantizeDistribution`,
  {forward}`TauCeti.Symbol.waveFrontSet_eq_iInter_characteristicSet`: *the wave front set by
  elliptic test operators*, $`\operatorname{WF}(T) = \bigcap \operatorname{Char}(c)` over the
  properly supported $`c` of order $`0` with $`\operatorname{Op}(c) T` smooth.
* {forward}`TauCeti.Symbol.vectorWaveFrontSet_quantizeDistribution_subset`: *microlocality of
  systems*, $`\operatorname{WF}(\operatorname{Op}(a) T) \subseteq \operatorname{WF}(T)` for
  $`V`-valued $`T`.
* {forward}`TauCeti.Symbol.vectorWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn`,
  {forward}`TauCeti.Symbol.vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet`:
  *microlocal elliptic regularity of systems*,
  $`\operatorname{WF}(T) \subseteq \operatorname{WF}(\operatorname{Op}(a) T) \cup \operatorname{Char}(a)`.
* {forward}`TauCeti.Symbol.vectorWaveFrontSet_quantizeDistribution_sdiff_characteristicSet_eq`:
  $`\operatorname{WF}(\operatorname{Op}(a) T) \setminus \operatorname{Char}(a) = \operatorname{WF}(T) \setminus \operatorname{Char}(a)`
  for systems.
* {forward}`TauCeti.Symbol.isMicrolocallySmoothAt_re_inner_of_quantizeDistribution`: *microlocal
  elliptic regularity of systems for real parts*: if every
  $`\operatorname{Re} \langle w, \operatorname{Op}(a) T \rangle` is microlocally smooth at
  $`(x, \xi)` and neither $`(x, \xi)` nor $`(x, -\xi)` lies in $`\operatorname{Char}(a)`, then so is
  every $`\operatorname{Re} \langle v, T \rangle`. This is how a system acts on the components of a
  real functional on vector-valued test functions.
* {forward}`TauCeti.Symbol.vectorSobolevWaveFrontSet_quantizeDistribution_subset`,
  {forward}`TauCeti.Symbol.vectorSobolevSingularSupport_quantizeDistribution_subset`,
  {forward}`TauCeti.Symbol.vectorSobolevWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn`,
  {forward}`TauCeti.Symbol.vectorSobolevWaveFrontSet_subset_quantizeDistribution_union_characteristicSet`,
  {forward}`TauCeti.Symbol.isMicrolocallySobolevAt_re_inner_of_quantizeDistribution`: the same for
  the $`H^s` wave front sets of systems, which lose at most $`m` orders and, off
  $`\operatorname{Char}(a)`, gain them back; the last statement is the form for real parts of
  components.
* {forward}`TauCeti.Symbol.exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_subset`,
  {forward}`TauCeti.Symbol.exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_eq_empty`:
  a properly supported test symbol of order $`0`, the identity over a compact set of positions and a
  closed cone of frequencies, such that $`\operatorname{WF}(\operatorname{Op}(c) T)` lies in a given
  conic neighbourhood of them for every $`V`-valued $`T`, so that $`\operatorname{Op}(c) T` is
  smooth for every $`T` smooth there.
* {forward (full := TauCeti.Symbol.exists_notMem_characteristicSet_and_vectorWaveFrontSet_quantizeDistribution_eq_empty)}`exists_notMem_characteristicSet_and_vectorWaveFrontSet_quantizeDistribution_eq_empty`,
  in the namespace {name}`TauCeti.Symbol`, and
  {forward}`TauCeti.Symbol.notMem_vectorWaveFrontSet_iff_exists_quantizeDistribution`,
  {forward}`TauCeti.Symbol.vectorWaveFrontSet_eq_iInter_characteristicSet`: *the wave front set of a
  system by elliptic test operators*.

## References

* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, September 2008, Lecture I,
  Proposition 7.3 ($`\operatorname{WF}(Pu) \subseteq \operatorname{WF}(u)` for properly supported
  operators) and §7 (microlocal parametrices,
  $`\operatorname{WF}(u) \subseteq \operatorname{WF}(Pu) \cup \operatorname{Char}(P)`).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985, §18.1
  (properly supported pseudodifferential operators and wave front sets, and the description of
  $`\operatorname{WF}(u)` as the intersection of the characteristic sets of the properly supported
  operators of order $`0` mapping $`u` to a smooth function).
* L. Hörmander, _Lectures on Nonlinear Hyperbolic Differential Equations_, Springer, 1997,
  §11.1 (the $`H^s` wave front set and its behaviour under pseudodifferential operators).
-/

public section

noncomputable section

open MeasureTheory Complex Set Metric TopologicalSpace Distribution TemperedDistribution
open scoped SchwartzMap Distributions ContDiff BesselPotentialSpace Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m R : ℝ} {a : Symbol n ℂ ℂ m}

/-- The transpose
$`\operatorname{Op}(a)^t \varphi = \operatorname{conj}(\operatorname{Op}(a)^* \varphi)` of a
properly supported operator on a real test function {lean}`φ`, as in the definition of
{name}`TauCeti.Symbol.quantizeDistribution`. -/
private abbrev transposeTest (ha : a.HasNearDiagonalKernel R)
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) :=
  TestFunction.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap
    (adjointTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ))

/-- The transpose of $`\operatorname{Op}(a)` pairs with test functions as $`\operatorname{Op}(a)`
does: $`\int \operatorname{Op}(a)^t \varphi \cdot u = \int \varphi \cdot \operatorname{Op}(a) u`. -/
private theorem integral_mul_transposeTest (ha : a.HasNearDiagonalKernel R)
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∫ x, transposeTest ha φ x * u x = ∫ x, (φ x : ℂ) * quantizeTestFunctionCLM ha u x := by
  have hloc (f : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) :
      LocallyIntegrableOn f (⊤ : Opens (CoordinateSpace n)) volume :=
    f.continuous.locallyIntegrable.locallyIntegrableOn _
  have h := congr($(quantizeDistribution_ofFun ha u) φ)
  rw [quantizeDistribution_apply, Distribution.complexPairing_ofFun (hloc u),
    Distribution.ofFun_apply (hloc _)] at h
  simpa [Complex.real_smul] using h

/-- The transpose of $`\operatorname{Op}(\psi a)` pairs with a test function {lean}`u` supported in
{lean}`U` as $`\operatorname{Op}(a)` does, when $`\psi = 1` on the closed {lean}`R`-neighbourhood of
{lean}`U`:
$`\int \operatorname{Op}(\psi a)^t \varphi \cdot u = \int \varphi \cdot \operatorname{Op}(a) u`. -/
private theorem integral_mul_transposeUniformCLM_cutoff_comp (ha : a.HasNearDiagonalKernel R)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {U : Set (CoordinateSpace n)} (hψU : EqOn ψ 1 (cthickening R U))
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) {u : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (huU : tsupport u ⊆ U) :
    ∫ x, transposeUniformCLM ((cutoff ℂ hψ).comp a)
        ((hasCompactSpatialSupport_cutoff hψ hψc).comp_right a).isUniform
        (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ)) x * u x =
      ∫ x, (φ x : ℂ) * quantizeTestFunctionCLM ha u x := by
  set hb := ((hasCompactSpatialSupport_cutoff (V := ℂ) hψ hψc).comp_right a).isUniform
  -- On `u`, `Op(ψ a) u = Op(a) u`, since `Op(a) u` is supported where `ψ = 1`.
  have hu : TestFunction.toSchwartzMapCLM ℝ u = u.hasCompactSupport.toSchwartzMap u.contDiff := by
    ext y
    rw [TestFunction.toSchwartzMapCLM_apply, HasCompactSupport.toSchwartzMap_toFun]
  have hop (x : CoordinateSpace n) :
      quantizeUniformCLM _ hb (TestFunction.toSchwartzMapCLM ℝ u) x =
        quantizeTestFunctionCLM ha u x := by
    rw [quantizeUniformCLM_apply, quantizeTestFunctionCLM_apply, hu,
      ha.quantizeSchwartzValue_cutoff_comp hψ (hψU.mono (cthickening_subset_of_subset R ?_))]
    rwa [← hu, TestFunction.coe_toSchwartzMapCLM]
  calc ∫ x, transposeUniformCLM _ hb
        (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ)) x * u x
      = ∫ x, transposeUniformCLM _ hb
          (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ)) x *
            TestFunction.toSchwartzMapCLM ℝ u x := by
        simp only [TestFunction.toSchwartzMapCLM_apply]
    _ = ∫ x, TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ) x *
          quantizeUniformCLM _ hb (TestFunction.toSchwartzMapCLM ℝ u) x :=
        (integral_mul_quantizeUniformCLM _ hb _ _).symm
    _ = ∫ x, (φ x : ℂ) * quantizeTestFunctionCLM ha u x := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [hop x, TestFunction.toSchwartzMapCLM_apply, TestFunction.postcompCLM_apply,
          Function.comp_apply, Complex.ofRealCLM_apply]

/-- *Transposes are local.* If $`\psi = 1` on the closed {lean}`R`-neighbourhood of an open set
{lean}`U`, then the transposes of $`\operatorname{Op}(a)` and of $`\operatorname{Op}(\psi a)` agree
on {lean}`U`: both operators agree on the test functions supported in {lean}`U`, and the transposes
are smooth. -/
private theorem eqOn_transposeTest (ha : a.HasNearDiagonalKernel R) {ψ : CoordinateSpace n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {U : Set (CoordinateSpace n)}
    (hU : IsOpen U) (hψU : EqOn ψ 1 (cthickening R U))
    (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    EqOn (transposeTest ha φ) (transposeUniformCLM ((cutoff ℂ hψ).comp a)
      ((hasCompactSpatialSupport_cutoff hψ hψc).comp_right a).isUniform
      (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ))) U := by
  set b := transposeUniformCLM ((cutoff ℂ hψ).comp a)
    ((hasCompactSpatialSupport_cutoff hψ hψc).comp_right a).isUniform
    (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ))
  -- Compare the multiplication operators by the two transposes, tested against every compactly
  -- supported Schwartz function `u` supported in `U`, viewed as a test function.
  have hK {g : CoordinateSpace n → ℂ} (hg : Continuous g) :
      ContinuousOn (fun y ↦ ContinuousLinearMap.mul ℂ ℂ (g y)) U :=
    ((ContinuousLinearMap.mul ℂ ℂ).continuous.comp hg).continuousOn
  intro x hx
  have h := hU.eqOn_of_integral_clm_apply_eq (μ := volume) (hK (transposeTest ha φ).continuous)
    (hK b.continuous) (fun u hu huU ↦ ?_) hx
  · simpa using congr($h 1)
  set v : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) := u.toTestFunction hu (subset_univ _)
  have hv : ⇑v = u := SchwartzMap.coe_toTestFunction u hu _
  have h₁ := integral_mul_transposeTest ha φ v
  have h₂ := integral_mul_transposeUniformCLM_cutoff_comp ha hψ hψc hψU φ (u := v) (hv ▸ huU)
  rw [hv] at h₁ h₂
  simp only [ContinuousLinearMap.mul_apply']
  rw [h₁, h₂]

/-- *Localizing a properly supported operator.* Let {lean}`χ` be a test function supported in an
open set {lean}`U`, and {lean}`ψ` a compactly supported smooth function equal to $`1` on the closed
{lean}`R`-neighbourhood of {lean}`U`. On the cut-off distribution $`\chi T`, the properly supported
operator $`\operatorname{Op}(a)` is the quantization on tempered distributions of the symbol
$`\psi a`, which has compact spatial support. -/
theorem quantizeDistribution_toDistribution_cutoffTempered (ha : a.HasNearDiagonalKernel R)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {U : Set (CoordinateSpace n)} (hU : IsOpen U) (hψU : EqOn ψ 1 (cthickening R U))
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) {χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hχU : tsupport χ ⊆ U) :
    quantizeDistribution ha (toDistribution ⊤ (T.cutoffTempered χ)) =
      toDistribution ⊤ (quantizeTempered ℂ ((cutoff ℂ hψ).comp a)
        ((hasCompactSpatialSupport_cutoff hψ hψc).comp_right a).isUniform
        (T.cutoffTempered χ)) := by
  ext φ
  rw [quantizeDistribution_apply, complexPairing_toDistribution, toDistribution_apply,
    quantizeTempered_apply_apply]
  refine T.cutoffTempered_apply_congr χ fun x hx ↦ ?_
  rw [TestFunction.toSchwartzMapCLM_apply, eqOn_transposeTest ha hψ hψc hU hψU φ (hχU hx)]

/-- *Reduction to the Sobolev case.* On a cut-off distribution $`\chi T`, which lies in some $`H^t`,
$`\operatorname{Op}(a)` is the quantization on $`H^t` of a symbol with compact spatial support: take
the cut-off symbol $`\psi a`, with $`\psi = 1` on the closed {lean}`R`-neighbourhood of a
neighbourhood of $`\operatorname{supp}(\chi)`. This symbol agrees with {lean}`a` at the positions of
$`\operatorname{supp}(\chi)`. -/
private theorem exists_quantizeDistribution_toDistribution_cutoffTempered_eq
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ))
    (χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ (b : Symbol n ℂ ℂ (0 + m)) (hb : b.HasCompactSpatialSupport) (t : ℝ)
      (u : H^{t}(CoordinateSpace n, ℂ)), T.cutoffTempered χ = u.toDistr ∧
        quantizeDistribution ha (toDistribution ⊤ (T.cutoffTempered χ)) =
          toDistribution ⊤ (b.quantizeSobolev hb t u).toDistr ∧
        ∀ x ∈ tsupport χ, ∀ ξ, b.coefficient (x, ξ) = a.coefficient (x, ξ) := by
  -- A cutoff `ψ = 1` on the closed `R`-neighbourhood of the open set `U = thickening 1 (supp χ)`.
  have hK : IsCompact (cthickening R (cthickening 1 (tsupport χ))) :=
    χ.hasCompactSupport.isCompact.cthickening.cthickening
  obtain ⟨ψ, hψ, -, hψ1, hψc, -⟩ := hK.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hψU : EqOn ψ 1 (cthickening R (thickening 1 (tsupport χ))) := fun x hx ↦ by
    simpa using interior_subset (hψ1 (cthickening_subset_of_subset R
      (thickening_subset_cthickening _ _) hx))
  have hb := (hasCompactSpatialSupport_cutoff (V := ℂ) hψ hψc).comp_right a
  -- `χ T ∈ H^t` for some `t`, and `Op(a) (χ T) = Op(ψ a) (χ T)` there.
  obtain ⟨t, ht⟩ := T.exists_memSobolev_cutoffTempered χ
  refine ⟨_, hb, t, ht.toBesselPotentialSpace, ht.toBesselPotentialSpace_toDistr.symm, ?_,
    fun x hx ξ ↦ ?_⟩
  · rw [toDistr_quantizeSobolev, ht.toBesselPotentialSpace_toDistr]
    exact quantizeDistribution_toDistribution_cutoffTempered ha hψ hψc isOpen_thickening hψU T
      (self_subset_thickening one_pos _)
  · have hx1 : ψ x = 1 :=
      hψU (self_subset_cthickening _ (self_subset_thickening one_pos _ hx))
    simp [hx1]

/-- Microlocality on cut-off distributions: if $`\chi T` is microlocally smooth at $`(x_0, \xi_0)`,
so is $`\operatorname{Op}(a) (\chi T)`. Since $`\chi T` lies in some $`H^t` and
$`\operatorname{Op}(a) (\chi T) = \operatorname{Op}(\psi a) (\chi T)` for a cutoff $`\psi`, this is
microlocality of operators with compact spatial support on $`H^t`. -/
private theorem isMicrolocallySmoothAt_quantizeDistribution_toDistribution_cutoffTempered
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ))
    (χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) {x₀ ξ₀ : CoordinateSpace n} (hξ₀ : ξ₀ ≠ 0)
    (h : (toDistribution ⊤ (T.cutoffTempered χ)).IsMicrolocallySmoothAt x₀ ξ₀) :
    (quantizeDistribution ha (toDistribution ⊤ (T.cutoffTempered χ))).IsMicrolocallySmoothAt
      x₀ ξ₀ := by
  obtain ⟨b, hb, t, u, hu, hOp, -⟩ :=
    exists_quantizeDistribution_toDistribution_cutoffTempered_eq ha T χ
  by_contra hn
  have hmem := waveFrontSet_toDistribution_quantizeSobolev_subset hb t u
    (hOp ▸ mem_waveFrontSet_iff.2 ⟨trivial, hξ₀, hn⟩)
  exact (mem_waveFrontSet_iff.1 (hu ▸ hmem)).2.2 h

/-- *Localizing the input.* For every point {lean}`x₀` there is a test function $`\chi`, supported
on a neighbourhood of {lean}`x₀`, such that $`T - \chi T` vanishes near {lean}`x₀`, and so does
$`\operatorname{Op}(a) (T - \chi T)`: take $`\chi = 1` on a ball about {lean}`x₀` of radius larger
than {lean}`R`, so that $`\operatorname{Op}(a)`, which enlarges supports by at most {lean}`R`, maps
$`T - \chi T` to a distribution vanishing near {lean}`x₀`. -/
private theorem exists_notMem_dsupport_sub_cutoffTempered (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (x₀ : CoordinateSpace n) :
    ∃ χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ),
      x₀ ∉ dsupport (T - toDistribution ⊤ (T.cutoffTempered χ)) ∧
        x₀ ∉ dsupport (quantizeDistribution ha (T - toDistribution ⊤ (T.cutoffTempered χ))) ∧
          tsupport χ ∈ 𝓝 x₀ := by
  -- A cutoff `χ = 1` on `ball x₀ r`, where `r > R`.
  set r : ℝ := |R| + 1
  have hr₀ : 0 < r := by positivity
  let ρ : ContDiffBump x₀ := ⟨r, 2 * r, hr₀, by linarith⟩
  let χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) :=
    ⟨fun x ↦ (ρ x : ℂ), ofRealCLM.contDiff.comp ρ.contDiff,
      ρ.hasCompactSupport.comp_left ofReal_zero, subset_univ _⟩
  -- `χ` is the bump function `ρ`, viewed as a complex-valued test function.
  have hχx (x : CoordinateSpace n) : χ x = ρ x := (rfl)
  -- `T - χ T` vanishes on `ball x₀ r`.
  have hdsupp : dsupport (T - toDistribution ⊤ (T.cutoffTempered χ)) ⊆ (ball x₀ r)ᶜ := by
    refine subset_compl_comm.1 fun x hx hx' ↦
      ((T.isVanishingOn_sub_toDistribution_cutoffTempered fun y hy ↦ ?_).disjoint_dsupport
        isOpen_ball).ne_of_mem hx hx' rfl
    rw [hχx, ρ.one_of_mem_closedBall (ball_subset_closedBall hy), ofReal_one]
  exact ⟨χ, fun h ↦ hdsupp h (mem_ball_self hr₀), fun h ↦ notMem_cthickening_compl_ball
    (by linarith [le_abs_self R]) hr₀ (cthickening_subset_of_subset R hdsupp
      (dsupport_quantizeDistribution_subset ha _ h)),
    Filter.mem_of_superset (ball_mem_nhds x₀ hr₀) fun y hy ↦ subset_tsupport _ (by
      rw [Function.mem_support, hχx, ρ.one_of_mem_closedBall (ball_subset_closedBall hy)]
      exact one_ne_zero)⟩

/-- *Microlocality of properly supported pseudodifferential operators.* For a scalar symbol
{lean}`a` whose quantization has kernel supported within distance {lean}`R` of the diagonal, and
every distribution {lean}`T` on $`\mathbb{R}^n`, the wave front set of $`\operatorname{Op}(a) T` is
contained in the wave front set of {lean}`T`:
$`\operatorname{WF}(\operatorname{Op}(a) T) \subseteq \operatorname{WF}(T)`. -/
theorem waveFrontSet_quantizeDistribution_subset (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).waveFrontSet ⊆ T.waveFrontSet := by
  rintro ⟨x₀, ξ₀⟩ hp
  obtain ⟨-, hξ₀, hnot⟩ := mem_waveFrontSet_iff.1 hp
  refine mem_waveFrontSet_iff.2 ⟨trivial, hξ₀, fun hT ↦ hnot ?_⟩
  obtain ⟨χ, hTD, hOpTD, -⟩ := exists_notMem_dsupport_sub_cutoffTempered ha T x₀
  set D := toDistribution ⊤ (T.cutoffTempered χ)
  -- `χ T` agrees with `T` near `x₀`, so it is microlocally smooth at `(x₀, ξ₀)`.
  have hD : D.IsMicrolocallySmoothAt x₀ ξ₀ := by
    convert hT.add ((isMicrolocallySmoothAt_of_notMem_dsupport trivial hTD ξ₀).smul (-1)) using 1
    module
  rw [← add_sub_cancel D T, map_add]
  exact (isMicrolocallySmoothAt_quantizeDistribution_toDistribution_cutoffTempered ha T χ hξ₀
    hD).add (isMicrolocallySmoothAt_of_notMem_dsupport trivial hOpTD ξ₀)

/-- *Pseudolocality of properly supported pseudodifferential operators.* For a scalar symbol
{lean}`a` whose quantization has kernel supported within distance {lean}`R` of the diagonal, and
every distribution {lean}`T` on $`\mathbb{R}^n`, $`\operatorname{Op}(a) T` is smooth wherever
{lean}`T` is: the singular support of $`\operatorname{Op}(a) T` is contained in that of {lean}`T`.
-/
theorem singularSupport_quantizeDistribution_subset (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).singularSupport ⊆ T.singularSupport := by
  rw [← fst_image_waveFrontSet, ← fst_image_waveFrontSet]
  exact image_mono (waveFrontSet_quantizeDistribution_subset ha T)

/-- *Pseudolocality transfers local regularity from cut-offs.* Let {lean}`P` be a property of
distributions on $`\mathbb{R}^n` which is preserved by sums and holds for every distribution smooth
near {lean}`x`. If $`P (\operatorname{Op}(a) (\chi T))` for every test function $`\chi` supported in
an open set $`G \ni x`, then $`P(\operatorname{Op}(a) T)`. Indeed, for $`\chi` equal to one near
{lean}`x`, $`\operatorname{Op}(a) (T - \chi T)` is smooth near {lean}`x`, since $`T - \chi T`
vanishes there and $`\operatorname{Op}(a)` is pseudolocal. -/
theorem quantizeDistribution_of_forall_cutoffTempered (ha : a.HasNearDiagonalKernel R)
    {P : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ) → Prop} {x : CoordinateSpace n}
    (add : ∀ S S', P S → P S' → P (S + S'))
    (of_notMem_singularSupport : ∀ S, x ∉ S.singularSupport → P S)
    {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)} {G : Set (CoordinateSpace n)} (hG : IsOpen G)
    (hx : x ∈ G)
    (h : ∀ χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ), tsupport χ ⊆ G →
      P (quantizeDistribution ha (toDistribution ⊤ (T.cutoffTempered χ)))) :
    P (quantizeDistribution ha T) := by
  obtain ⟨χ, V, hV, hxV, hV1, hχG⟩ := TestFunction.exists_eqOn_one_tsupport_subset (n := ⊤)
    (𝕜 := ℂ) (Ω := ⊤) (hG.mem_nhds hx) trivial
  set D := toDistribution ⊤ (T.cutoffTempered χ)
  -- `T - χ T` vanishes near `x`, so `Op(a) (T - χ T)` is smooth near `x`.
  have hxs : x ∉ (quantizeDistribution ha (T - D)).singularSupport := fun hx ↦
    ((T.isVanishingOn_sub_toDistribution_cutoffTempered fun y hy ↦ hV1 hy).disjoint_dsupport
      hV).ne_of_mem hxV ((T - D).singularSupport_subset_dsupport
        (singularSupport_quantizeDistribution_subset ha _ hx)) rfl
  rw [← add_sub_cancel D T, map_add]
  exact add _ _ (h χ hχG) (of_notMem_singularSupport _ hxs)

/-! ### The transpose action on real distributions -/

/-- *The transpose of the real part of $`\operatorname{Op}(a)` in terms of
$`\operatorname{Op}(a^*)`.* The distribution
$`\varphi \mapsto T (\operatorname{Re} (\operatorname{Op}(a) \varphi))` is the average of the
quantization on distributions of the adjoint symbol applied to {lean}`T`
({name}`TauCeti.Symbol.quantizeDistribution_properAdjoint_apply`) and of the conjugate of the same
quantization applied to the conjugate of {lean}`T`. -/
theorem smul_add_apply_eq_re_quantizeTestFunctionCLM (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) :
    ((2⁻¹ : ℂ) • (quantizeDistribution (ha.properAdjoint (lt_add_one R)) T +
      mapCLM (Ω := (⊤ : Opens (CoordinateSpace n))) Complex.conjCLE.toContinuousLinearMap
        (quantizeDistribution (ha.properAdjoint (lt_add_one R))
          (mapCLM (Ω := (⊤ : Opens (CoordinateSpace n)))
            Complex.conjCLE.toContinuousLinearMap T)))) φ =
      T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ))) := by
  set conj := mapCLM (Ω := (⊤ : Opens (CoordinateSpace n))) Complex.conjCLE.toContinuousLinearMap
  set Q := quantizeDistribution (ha.properAdjoint (lt_add_one R))
  -- With `g = Op(a) φ`, `Q S φ = S (Re g) - i S (Im g)` for every distribution `S`.
  set g := quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)
  have hre : TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap g) =
        TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM g := by
    ext y
    simp
  have him : TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap g) =
        -TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM g := by
    ext y
    simp
  have hQ (S : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) : Q S φ =
      S (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM g) -
        I * S (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM g) := by
    rw [quantizeDistribution_properAdjoint_apply ha (lt_add_one R), complexPairing_apply, hre,
      him, map_neg]
    ring
  simp only [_root_.smul_apply, _root_.add_apply, conj, mapCLM_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, hQ, map_sub, map_mul,
    Complex.conj_conj, Complex.conj_I, smul_eq_mul]
  ring

/-- *The transpose of a properly supported operator maps local regularity like
$`\operatorname{Op}(a)`.* Let $`P` and $`Q` be properties of distributions on $`\mathbb{R}^n`, both
preserved by complex conjugation, with $`Q` preserved by sums and complex multiples, such that
$`\operatorname{Op}(b)` maps $`P` into $`Q` for every symbol $`b` of order {lean}`m` whose
quantization has kernel supported near the diagonal. For a distribution {lean}`T`, the transpose
$`\varphi \mapsto T (\operatorname{Re} (\operatorname{Op}(a) \varphi))` of the real part of
$`\operatorname{Op}(a)` is a distribution $`D` with $`Q(D)` whenever $`P(T)`. Indeed $`D` is the
average of the quantization on distributions of the adjoint symbol, of order {lean}`m`, applied to
{lean}`T` and of the conjugate of the same quantization applied to the conjugate of {lean}`T`
({name}`TauCeti.Symbol.smul_add_apply_eq_re_quantizeTestFunctionCLM`). -/
theorem exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_imp
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ, D φ = T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)))) ∧
      ∀ {P Q : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ) → Prop},
        (∀ {R' : ℝ} {b : Symbol n ℂ ℂ m} (hb : b.HasNearDiagonalKernel R') {S}, P S →
          Q (quantizeDistribution hb S)) →
        (∀ {S}, P S → P (mapCLM Complex.conjCLE.toContinuousLinearMap S)) →
        (∀ {S}, Q S → Q (mapCLM Complex.conjCLE.toContinuousLinearMap S)) →
        (∀ {S S'}, Q S → Q S' → Q (S + S')) → (∀ (c : ℂ) {S}, Q S → Q (c • S)) → P T → Q D :=
  ⟨_, smul_add_apply_eq_re_quantizeTestFunctionCLM ha T, fun hPQ hP hQ add smul h ↦
    smul _ (add (hPQ _ h) (hQ (hPQ _ (hP h))))⟩

/-- *The transpose of a properly supported operator does not enlarge wave front sets.* Let {lean}`T`
be a distribution on $`\mathbb{R}^n` and {lean}`a` a scalar symbol whose quantization has kernel
supported within distance {lean}`R` of the diagonal. The transpose
$`\varphi \mapsto T (\operatorname{Re} (\operatorname{Op}(a) \varphi))` of the real part of
$`\operatorname{Op}(a)` is a distribution $`D`, and $`D` is microlocally smooth at every $`(x, \xi)`
with $`\xi \ne 0` at which {lean}`T` is. Indeed $`D` is the average of the quantization on
distributions of the adjoint symbol applied to {lean}`T`
({name}`TauCeti.Symbol.quantizeDistribution_properAdjoint_apply`) and of the conjugate of the same
quantization applied to the conjugate of {lean}`T`. -/
theorem exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySmoothAt
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ, D φ = T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)))) ∧
      ∀ x ξ, ξ ≠ 0 → T.IsMicrolocallySmoothAt x ξ → D.IsMicrolocallySmoothAt x ξ := by
  set conj := mapCLM (Ω := (⊤ : Opens (CoordinateSpace n))) Complex.conjCLE.toContinuousLinearMap
  set Q := quantizeDistribution (ha.properAdjoint (lt_add_one R))
  refine ⟨(2⁻¹ : ℂ) • (Q T + conj (Q (conj T))), smul_add_apply_eq_re_quantizeTestFunctionCLM ha T,
    fun x ξ hξ h ↦ ?_⟩
  -- `Q` does not enlarge wave front sets, and conjugation reflects them.
  have hQ (S : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (η : CoordinateSpace n) (hη : η ≠ 0)
      (hS : S.IsMicrolocallySmoothAt x η) : (Q S).IsMicrolocallySmoothAt x η := by
    by_contra hQη
    exact (mem_waveFrontSet_iff.1 (waveFrontSet_quantizeDistribution_subset _ S
      (mem_waveFrontSet_iff.2 ⟨trivial, hη, hQη⟩))).2.2 hS
  refine ((hQ T ξ hξ h).add (isMicrolocallySmoothAt_conj_iff.2
    (hQ _ (-ξ) (neg_ne_zero.2 hξ) (isMicrolocallySmoothAt_conj_iff.2 ?_)))).smul _
  rwa [neg_neg]

/-! ### The order shift of the $`H^s` wave front set -/

/-- The $`H^s` order shift on cut-off distributions: if $`\chi T` is microlocally $`H^s` at
$`(x_0, \xi_0)`, then $`\operatorname{Op}(a) (\chi T)` is microlocally $`H^{s - m}` there. Since
$`\chi T` lies in some $`H^t` and
$`\operatorname{Op}(a) (\chi T) = \operatorname{Op}(\psi a) (\chi T)` for a cutoff $`\psi`, this is
the order shift for operators with compact spatial support on $`H^t`. -/
private theorem isMicrolocallySobolevAt_quantizeDistribution_toDistribution_cutoffTempered
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ))
    (χ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)) {s : ℝ} {x₀ ξ₀ : CoordinateSpace n}
    (h : (toDistribution ⊤ (T.cutoffTempered χ)).IsMicrolocallySobolevAt s x₀ ξ₀) :
    (quantizeDistribution ha (toDistribution ⊤ (T.cutoffTempered χ))).IsMicrolocallySobolevAt
      (s - m) x₀ ξ₀ := by
  obtain ⟨b, hb, t, u, hu, hOp, -⟩ :=
    exists_quantizeDistribution_toDistribution_cutoffTempered_eq ha T χ
  rw [hOp]
  -- The cut-off symbol `b` has order `0 + m`.
  convert hb.isMicrolocallySobolevAt_toDistribution_quantizeSobolev (hu ▸ h) using 2
  rw [zero_add]

/-- *Microlocal Sobolev mapping of properly supported pseudodifferential operators.* For a scalar
symbol {lean}`a` of order {lean}`m` whose quantization has kernel supported within distance
{lean}`R` of the diagonal, if a distribution {lean}`T` on $`\mathbb{R}^n` is microlocally $`H^s` at
$`(x_0, \xi_0)`, then $`\operatorname{Op}(a) T` is microlocally $`H^{s - m}` at $`(x_0, \xi_0)`. -/
theorem isMicrolocallySobolevAt_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)} {s : ℝ} {x₀ ξ₀ : CoordinateSpace n}
    (hT : T.IsMicrolocallySobolevAt s x₀ ξ₀) :
    (quantizeDistribution ha T).IsMicrolocallySobolevAt (s - m) x₀ ξ₀ := by
  obtain ⟨χ, hTD, hOpTD, -⟩ := exists_notMem_dsupport_sub_cutoffTempered ha T x₀
  set D := toDistribution ⊤ (T.cutoffTempered χ)
  -- `χ T` agrees with `T` near `x₀`, so it is microlocally `H^s` at `(x₀, ξ₀)`.
  have hD : D.IsMicrolocallySobolevAt s x₀ ξ₀ := by
    convert hT.add (((isLocallySobolevAt_of_notMem_dsupport trivial hTD s).isMicrolocallySobolevAt
      ξ₀).smul (-1)) using 1
    module
  rw [← add_sub_cancel D T, map_add]
  exact (isMicrolocallySobolevAt_quantizeDistribution_toDistribution_cutoffTempered ha T χ
    hD).add ((isLocallySobolevAt_of_notMem_dsupport trivial hOpTD _).isMicrolocallySobolevAt ξ₀)

/-- *The order shift of the $`H^s` wave front set.* A scalar pseudodifferential operator of order
{lean}`m` whose kernel is supported within distance {lean}`R` of the diagonal loses at most
{lean}`m` orders of microlocal Sobolev regularity: for every distribution {lean}`T` on
$`\mathbb{R}^n` and every real {lean}`s`,
$`\operatorname{WF}_{s - m}(\operatorname{Op}(a) T) \subseteq \operatorname{WF}_s(T)`. -/
theorem sobolevWaveFrontSet_quantizeDistribution_subset (ha : a.HasNearDiagonalKernel R) (s : ℝ)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).sobolevWaveFrontSet (s - m) ⊆ T.sobolevWaveFrontSet s := by
  rintro ⟨x, ξ⟩ hp
  rw [mem_sobolevWaveFrontSet_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, fun hT ↦ hp.2.2 (isMicrolocallySobolevAt_quantizeDistribution ha hT)⟩

/-- *The order shift of the $`H^s` singular support.* For a scalar symbol {lean}`a` of order
{lean}`m` whose quantization has kernel supported within distance {lean}`R` of the diagonal,
$`\operatorname{Op}(a) T` is $`H^{s - m}` near every point near which the distribution {lean}`T` is
$`H^s`:
$`\operatorname{singsupp}_{s - m}(\operatorname{Op}(a) T) \subseteq \operatorname{singsupp}_s(T)`.
-/
theorem sobolevSingularSupport_quantizeDistribution_subset (ha : a.HasNearDiagonalKernel R)
    (s : ℝ) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).sobolevSingularSupport (s - m) ⊆ T.sobolevSingularSupport s := by
  rw [← fst_image_sobolevWaveFrontSet, ← fst_image_sobolevWaveFrontSet]
  exact image_mono (sobolevWaveFrontSet_quantizeDistribution_subset ha s T)

/-- *The transpose of a properly supported operator shifts microlocal Sobolev regularity.* Let
{lean}`T` be a distribution on $`\mathbb{R}^n` and {lean}`a` a scalar symbol of order {lean}`m`
whose quantization has kernel supported within distance {lean}`R` of the diagonal. The transpose
$`\varphi \mapsto T (\operatorname{Re} (\operatorname{Op}(a) \varphi))` of the real part of
$`\operatorname{Op}(a)` is a distribution $`D`, and $`D` is microlocally $`H^{s - m}` at every
$`(x, \xi)` at which {lean}`T` is microlocally $`H^s`. As for microlocal smoothness, $`D` is the
average of the quantization on distributions of the adjoint symbol, of order {lean}`m`, applied to
{lean}`T` and of the conjugate of the same quantization applied to the conjugate of {lean}`T`. -/
theorem exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySobolevAt
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ, D φ = T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)))) ∧
      ∀ s x ξ, T.IsMicrolocallySobolevAt s x ξ → D.IsMicrolocallySobolevAt (s - m) x ξ := by
  refine ⟨_, smul_add_apply_eq_re_quantizeTestFunctionCLM ha T, fun s x ξ h ↦ ?_⟩
  -- The adjoint quantization loses `m` orders, and conjugation reflects the covector.
  refine ((isMicrolocallySobolevAt_quantizeDistribution _ h).add
    (isMicrolocallySobolevAt_conj_iff.2 (isMicrolocallySobolevAt_quantizeDistribution _
      (isMicrolocallySobolevAt_conj_iff.2 ?_)))).smul _
  rwa [neg_neg]

end Symbol

end TauCeti

/-! ### Microlocal elliptic regularity -/

namespace Distribution

open TauCeti TauCeti.Symbol Set Filter
open scoped Topology

variable {n : ℕ} {m R R' s : ℝ} {a : Symbol n ℂ ℂ m} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
  {x ξ : CoordinateSpace n} {U Γ : Set (CoordinateSpace n)}

/-- *Microlocal elliptic regularity of properly supported pseudodifferential operators.* Let
{lean}`a` be a scalar symbol of order {lean}`m` whose quantization has kernel supported within
distance {lean}`R` of the diagonal, and which is elliptic at the frequencies of norm at least
{lean}`R'` in an open cone $`\Gamma \ni \xi`, at all positions of a neighbourhood {lean}`U` of
{lean}`x`. If $`\operatorname{Op}(a) T` is microlocally $`H^s` at $`(x, \xi)` for a distribution
{lean}`T` on $`\mathbb{R}^n`, then {lean}`T` is microlocally $`H^{s + m}` at $`(x, \xi)`. Thus
$`\operatorname{WF}_{s + m}(T) \subseteq \operatorname{WF}_s(\operatorname{Op}(a) T) \cup \operatorname{Char}(a)`,
where $`\operatorname{Char}(a)` is the set of $`(x, \xi)`, $`\xi \ne 0`, at which {lean}`a` is not
elliptic in this conic sense. No a priori regularity of {lean}`T` is assumed, and the symbol needs
neither compact spatial support nor estimates uniform in the position.
-/
theorem IsMicrolocallySobolevAt.of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    (hU : U ∈ 𝓝 x) (hΓ : IsOpen Γ) (hcone : ∀ r : ℝ, 0 < r → ∀ η ∈ Γ, r • η ∈ Γ) (hξ : ξ ∈ Γ)
    (hell : a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R' ≤ ‖p.2‖})
    (h : (quantizeDistribution ha T).IsMicrolocallySobolevAt s x ξ) :
    T.IsMicrolocallySobolevAt (s + m) x ξ := by
  obtain ⟨χ, hTD, hOpTD, hχx⟩ := exists_notMem_dsupport_sub_cutoffTempered ha T x
  -- `Op(a) (χ T)` agrees with `Op(a) T` near `x`, so it is microlocally `H^s` at `(x, ξ)`.
  have hOpD : (quantizeDistribution ha
      (toDistribution ⊤ (T.cutoffTempered χ))).IsMicrolocallySobolevAt s x ξ := by
    convert h.add (((isLocallySobolevAt_of_notMem_dsupport trivial hOpTD s).isMicrolocallySobolevAt
      ξ).smul (-1)) using 1
    rw [map_sub]
    module
  -- `χ T = u ∈ H^t` and `Op(a) (χ T) = Op(b) u`, where `b` has compact spatial support and agrees
  -- with `a` on `tsupport χ`, a neighbourhood of `x`; so `b` is elliptic near `(x, ξ)`.
  obtain ⟨b, hb, t, u, hu, hOp, hba⟩ :=
    exists_quantizeDistribution_toDistribution_cutoffTempered_eq ha T χ
  have hellb : b.IsEllipticOn {p | p.1 ∈ U ∩ tsupport χ ∧ p.2 ∈ Γ ∧ R' ≤ ‖p.2‖} := by
    refine (hell.mono fun _ hp ↦ ?_).congr (zero_add m) fun p hp ↦ hba p.1 hp.1.2 p.2
    exact ⟨hp.1.1, hp.2⟩
  -- Microlocal elliptic regularity on `H^t` makes `χ T` microlocally `H^{s + m}` at `(x, ξ)`, and
  -- `T - χ T` vanishes near `x`.
  have hD := hb.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev (Ω := ⊤)
    (inter_mem hU hχx) hΓ hcone hξ hellb (hOp ▸ hOpD)
  rw [zero_add, ← hu] at hD
  convert hD.add ((isLocallySobolevAt_of_notMem_dsupport trivial hTD _).isMicrolocallySobolevAt ξ)
    using 1
  exact (add_sub_cancel _ _).symm

/-- *Microlocal elliptic regularity of properly supported pseudodifferential operators, for
smoothness.* Let {lean}`a` be a scalar symbol whose quantization has kernel supported within
distance {lean}`R` of the diagonal, and which is elliptic at the frequencies of norm at least
{lean}`R'` in an open cone $`\Gamma \ni \xi`, at all positions of a neighbourhood {lean}`U` of
{lean}`x`. If $`\operatorname{Op}(a) T` is microlocally smooth at $`(x, \xi)` for a distribution
{lean}`T` on $`\mathbb{R}^n`, then so is {lean}`T`:
$`\operatorname{WF}(T) \subseteq \operatorname{WF}(\operatorname{Op}(a) T) \cup \operatorname{Char}(a)`.
-/
theorem IsMicrolocallySmoothAt.of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    (hU : U ∈ 𝓝 x) (hΓ : IsOpen Γ) (hcone : ∀ r : ℝ, 0 < r → ∀ η ∈ Γ, r • η ∈ Γ) (hξ : ξ ∈ Γ)
    (hell : a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R' ≤ ‖p.2‖})
    (h : (quantizeDistribution ha T).IsMicrolocallySmoothAt x ξ) :
    T.IsMicrolocallySmoothAt x ξ := by
  refine isMicrolocallySmoothAt_of_eventually_forall_isMicrolocallySobolevAt ?_
  -- Near `(x, ξ)`, `Op(a) T` is microlocally `H^s` for every `s`, and `a` stays elliptic.
  filter_upwards [isMicrolocallySmoothAt_iff_eventually_forall_isMicrolocallySobolevAt.1 h,
    prod_mem_nhds (interior_mem_nhds.2 hU) (hΓ.mem_nhds hξ)] with p hp hpW s
  simpa using (hp (s - m)).of_quantizeDistribution ha (mem_interior_iff_mem_nhds.1 hpW.1) hΓ hcone
    hpW.2 hell

end Distribution

namespace TauCeti

open Distribution Set Metric
open scoped Topology

variable {n : ℕ} {m R R' : ℝ}

namespace Symbol

/-- *Locally elliptic operators shift the $`H^s` wave front set by exactly their order.* If the
scalar symbol {lean}`a` of order {lean}`m` is elliptic near every position, at the frequencies of
norm at least a radius depending on the position, and $`\operatorname{Op}(a)` has kernel supported
within distance {lean}`R` of the diagonal, then
$`\operatorname{WF}_s(\operatorname{Op}(a) T) = \operatorname{WF}_{s + m}(T)` for every distribution
{lean}`T` on $`\mathbb{R}^n` and every real {lean}`s`. -/
theorem sobolevWaveFrontSet_quantizeDistribution_of_forall_isEllipticOn {a : Symbol n ℂ ℂ m}
    (hell : ∀ x, ∃ U ∈ 𝓝 x, ∃ R' : ℝ, a.IsEllipticOn {p | p.1 ∈ U ∧ R' ≤ ‖p.2‖})
    (ha : a.HasNearDiagonalKernel R) (s : ℝ) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).sobolevWaveFrontSet s = T.sobolevWaveFrontSet (s + m) := by
  refine Subset.antisymm
    (by simpa using sobolevWaveFrontSet_quantizeDistribution_subset ha (s + m) T) fun p hp ↦ ?_
  rw [mem_sobolevWaveFrontSet_iff] at hp ⊢
  obtain ⟨U, hU, R', hell⟩ := hell p.1
  exact ⟨hp.1, hp.2.1, fun h ↦ hp.2.2 (h.of_quantizeDistribution ha hU isOpen_univ
    (fun _ _ _ _ ↦ trivial) trivial (hell.mono fun q hq ↦ ⟨hq.1, hq.2.2⟩))⟩

/-- *Locally elliptic operators preserve the wave front set.* If the scalar symbol {lean}`a` is
elliptic near every position, at the frequencies of norm at least a radius depending on the
position, and $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R` of the
diagonal, then $`\operatorname{WF}(\operatorname{Op}(a) T) = \operatorname{WF}(T)` for every
distribution {lean}`T` on $`\mathbb{R}^n`. -/
theorem waveFrontSet_quantizeDistribution_of_forall_isEllipticOn {a : Symbol n ℂ ℂ m}
    (hell : ∀ x, ∃ U ∈ 𝓝 x, ∃ R' : ℝ, a.IsEllipticOn {p | p.1 ∈ U ∧ R' ≤ ‖p.2‖})
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).waveFrontSet = T.waveFrontSet := by
  refine Subset.antisymm (waveFrontSet_quantizeDistribution_subset ha T) fun p hp ↦ ?_
  rw [mem_waveFrontSet_iff] at hp ⊢
  obtain ⟨U, hU, R', hell⟩ := hell p.1
  exact ⟨hp.1, hp.2.1, fun h ↦ hp.2.2 (h.of_quantizeDistribution ha hU isOpen_univ
    (fun _ _ _ _ ↦ trivial) trivial (hell.mono fun q hq ↦ ⟨hq.1, hq.2.2⟩))⟩

end Symbol

/-- A symbol elliptic above a radius is elliptic near every position. -/
private theorem Symbol.IsEllipticAbove.forall_exists_isEllipticOn {a : Symbol n ℂ ℂ m}
    (hell : a.IsEllipticAbove R') :
    ∀ x : CoordinateSpace n, ∃ U ∈ 𝓝 x, ∃ R'' : ℝ, a.IsEllipticOn {p | p.1 ∈ U ∧ R'' ≤ ‖p.2‖} :=
  fun _ ↦ ⟨univ, Filter.univ_mem, R',
    (isEllipticAbove_iff_isEllipticOn.1 hell).mono fun _ hp ↦ hp.2⟩

/-- An elliptic classical symbol is elliptic near every position, above a radius depending on the
position. -/
private theorem ClassicalSymbol.IsElliptic.forall_exists_isEllipticOn
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) :
    ∀ x : CoordinateSpace n, ∃ U ∈ 𝓝 x, ∃ R' : ℝ,
      a.toSymbol.IsEllipticOn {p | p.1 ∈ U ∧ R' ≤ ‖p.2‖} := fun x ↦
  ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
    hell.exists_isEllipticOn (isCompact_closedBall x 1)⟩

/-- *Elliptic operators shift the $`H^s` wave front set by exactly their order.* If the scalar
symbol {lean}`a` of order {lean}`m` is elliptic above some radius and $`\operatorname{Op}(a)` has
kernel supported within distance {lean}`R` of the diagonal, then
$`\operatorname{WF}_s(\operatorname{Op}(a) T) = \operatorname{WF}_{s + m}(T)` for every distribution
{lean}`T` on $`\mathbb{R}^n` and every real {lean}`s`. -/
theorem Symbol.IsEllipticAbove.sobolevWaveFrontSet_quantizeDistribution {a : Symbol n ℂ ℂ m}
    (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R) (s : ℝ)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (Symbol.quantizeDistribution ha T).sobolevWaveFrontSet s = T.sobolevWaveFrontSet (s + m) :=
  Symbol.sobolevWaveFrontSet_quantizeDistribution_of_forall_isEllipticOn
    hell.forall_exists_isEllipticOn ha s T

/-- *Elliptic operators preserve the wave front set.* If the scalar symbol {lean}`a` is elliptic
above some radius and $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R` of the
diagonal, then $`\operatorname{WF}(\operatorname{Op}(a) T) = \operatorname{WF}(T)` for every
distribution {lean}`T` on $`\mathbb{R}^n`. -/
theorem Symbol.IsEllipticAbove.waveFrontSet_quantizeDistribution {a : Symbol n ℂ ℂ m}
    (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (Symbol.quantizeDistribution ha T).waveFrontSet = T.waveFrontSet :=
  Symbol.waveFrontSet_quantizeDistribution_of_forall_isEllipticOn
    hell.forall_exists_isEllipticOn ha T

/-- *Elliptic classical operators shift the $`H^s` wave front set by exactly their order.* If the
classical symbol {lean}`a` of order {lean}`m` is elliptic and $`\operatorname{Op}(a)` has kernel
supported within distance {lean}`R` of the diagonal, then
$`\operatorname{WF}_s(\operatorname{Op}(a) T) = \operatorname{WF}_{s + m}(T)` for every distribution
{lean}`T` on $`\mathbb{R}^n` and every real {lean}`s`. -/
theorem ClassicalSymbol.IsElliptic.sobolevWaveFrontSet_quantizeDistribution
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (s : ℝ) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (Symbol.quantizeDistribution ha T).sobolevWaveFrontSet s = T.sobolevWaveFrontSet (s + m) :=
  Symbol.sobolevWaveFrontSet_quantizeDistribution_of_forall_isEllipticOn
    hell.forall_exists_isEllipticOn ha s T

/-- *Elliptic classical operators preserve the wave front set.* If the classical symbol {lean}`a` is
elliptic and $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R` of the diagonal,
then $`\operatorname{WF}(\operatorname{Op}(a) T) = \operatorname{WF}(T)` for every distribution
{lean}`T` on $`\mathbb{R}^n`. -/
theorem ClassicalSymbol.IsElliptic.waveFrontSet_quantizeDistribution
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (Symbol.quantizeDistribution ha T).waveFrontSet = T.waveFrontSet :=
  Symbol.waveFrontSet_quantizeDistribution_of_forall_isEllipticOn
    hell.forall_exists_isEllipticOn ha T

end TauCeti

/-! ### Elliptic test operators

Properly supported operators of order $`0` detect the covectors at which a distribution is smooth.
If $`T` is microlocally smooth at $`(x_0, \xi_0)`, a microlocal cutoff $`c_0` living in a conic
neighbourhood of $`(x_0, \xi_0)` on which $`T` is smooth is the identity near $`(x_0, \xi_0)`.
Cutting its kernel off near the diagonal changes it by a smoothing symbol
({name}`TauCeti.Symbol.exists_isSmoothing_sub_and_hasNearDiagonalKernel`), which changes neither the
characteristic set ({name}`TauCeti.Symbol.characteristicSet_eq_of_isSmoothing_sub`) nor the
singularities of the output away from the conic support of $`c_0`
({forward}`TauCeti.Symbol.notMem_waveFrontSet_quantizeDistribution_of_isSmoothing_sub`). So the
resulting properly supported $`c` is not characteristic at $`(x_0, \xi_0)`, and
$`\operatorname{Op}(c) T` is smooth. With microlocal elliptic regularity this identifies the
Fourier-decay definition of the wave front set of an arbitrary distribution with the definition by
elliptic test operators. The construction is carried out for systems below, and the scalar
statements are its case $`V = \mathbb{C}`.

The same statement with $`b = 0` says that a properly supported smoothing operator
$`\operatorname{Op}(a)` maps every distribution $`T` to a smooth one. Its transpose on real test
functions does too
({forward}`TauCeti.Symbol.waveFrontSet_eq_empty_of_forall_apply_eq_re_quantizeTestFunctionCLM`),
since the adjoint symbol of a smoothing symbol is smoothing. -/

namespace TauCeti

namespace Symbol

open Distribution Set Metric
open scoped Topology

variable {n : ℕ} {m R : ℝ} {a : Symbol n ℂ ℂ m}

/-- *Properly supported operators are smoothing where their symbol vanishes conically, up to a
smoothing symbol.* Let {lean}`a` be a scalar symbol whose quantization has kernel supported within
distance {lean}`R` of the diagonal, and let $`a - b` be smoothing for a symbol {lean}`b` which
vanishes at large frequencies conically near $`(x_0, \xi_0)`: $`b(x, \xi) = 0` for $`x` in a
neighbourhood {lean}`U` of {lean}`x₀` and $`\xi` of norm at least {lean}`R'` in an open cone
{lean}`Γ` containing {lean}`ξ₀`. Then $`(x_0, \xi_0)` does not lie in the wave front set of
$`\operatorname{Op}(a) T`, for every distribution {lean}`T` on $`\mathbb{R}^n`. The symbol {lean}`b`
need not be properly supported. -/
theorem notMem_waveFrontSet_quantizeDistribution_of_isSmoothing_sub
    (ha : a.HasNearDiagonalKernel R) {b : Symbol n ℂ ℂ m} (hab : (a - b).IsSmoothing)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) {x₀ ξ₀ : CoordinateSpace n}
    {U Γ : Set (CoordinateSpace n)} (hU : U ∈ 𝓝 x₀) (hΓ : IsOpen Γ) (hξ₀ : ξ₀ ∈ Γ)
    (hcone : ∀ s : ℝ, 0 < s → ∀ η ∈ Γ, s • η ∈ Γ) {R' : ℝ}
    (hbΓ : ∀ x ∈ U, ∀ ξ ∈ Γ, R' ≤ ‖ξ‖ → b.coefficient (x, ξ) = 0) :
    (x₀, ξ₀) ∉ (quantizeDistribution ha T).waveFrontSet := by
  intro hp
  obtain ⟨-, hξ0, hnot⟩ := mem_waveFrontSet_iff.1 hp
  -- `Op(a) T` agrees near `x₀` with `Op(a) (χ T) = Op(a') u`, where `u ∈ H^t` and `a'` has compact
  -- spatial support and agrees with `a` on `supp χ`, a neighbourhood of `x₀`.
  obtain ⟨χ, -, hOpTD, hχx₀⟩ := exists_notMem_dsupport_sub_cutoffTempered ha T x₀
  obtain ⟨a', ha', t, u, -, hOp, ha'a⟩ :=
    exists_quantizeDistribution_toDistribution_cutoffTempered_eq ha T χ
  refine hnot ?_
  rw [← add_sub_cancel (toDistribution ⊤ (T.cutoffTempered χ)) T, map_add, hOp]
  refine IsMicrolocallySmoothAt.add ?_ (isMicrolocallySmoothAt_of_notMem_dsupport trivial hOpTD ξ₀)
  -- A cutoff `φ` equal to `1` on the unit ball about `x₀`, and the smoothing symbol `s = φ (a - b)`
  -- with compact spatial support: `Op(a') u = Op(a' - s) u + Op(s) u`.
  let ρ : ContDiffBump x₀ := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ : ContDiff ℝ ∞ fun x ↦ (ρ x : ℂ) := ofRealCLM.contDiff.comp ρ.contDiff
  have hφc : HasCompactSupport fun x ↦ (ρ x : ℂ) := ρ.hasCompactSupport.comp_left ofReal_zero
  set s : Symbol n ℂ ℂ (0 + m) := inclusion (zero_add m).ge (smulLeft hφ (a - b))
  have hs : s.IsSmoothing := (hab.smulLeft hφ).inclusion _
  have hsc : s.HasCompactSpatialSupport :=
    (hasCompactSpatialSupport_smulLeft hφ hφc _).of_coefficient_eq (coefficient_inclusion _ _)
  have he := ha'.sub hsc
  rw [← sub_add_cancel (a'.quantizeSobolev ha' t u).toDistr (s.quantizeSobolev hsc t u).toDistr,
    ← toDistr_quantizeSobolev_sub_apply ha' hsc he, map_add]
  refine IsMicrolocallySmoothAt.add (isMicrolocallySmoothAt_of_notMem_waveFrontSet trivial hξ0 ?_)
    (isMicrolocallySmoothAt_of_notMem_waveFrontSet trivial hξ0 ?_)
  · -- Near `x₀`, `a' - s = a - (a - b) = b`, which vanishes conically.
    refine notMem_waveFrontSet_toDistribution_quantizeSobolev_of_eq_zero he t u
      (Filter.inter_mem (Filter.inter_mem hU (ball_mem_nhds x₀ one_pos)) hχx₀) hΓ hξ₀ hcone
      (R := R') fun x hx ξ hξ hR ↦ ?_
    have hρ : ρ x = 1 := ρ.one_of_mem_closedBall (ball_subset_closedBall hx.1.2)
    simp [s, ha'a x hx.2 ξ, hρ, hbΓ x hx.1.1 ξ hξ hR]
  · -- `Op(s) u` lies in every `H^r`.
    rw [TemperedDistribution.waveFrontSet_toDistribution_eq_empty
      fun r ↦ hs.memSobolev_toDistr_quantizeSobolev hsc t r u]
    exact notMem_empty _

/-- *Properly supported operators are smooth off the conic support of their symbol, up to a
smoothing symbol.* Let {lean}`a` be a scalar symbol whose quantization has kernel supported within
distance {lean}`R` of the diagonal, and let $`a - b` be smoothing for a symbol {lean}`b` which
vanishes outside $`K \times F`, for a closed set {lean}`K` of positions and a closed cone {lean}`F`
of frequencies. Then $`\operatorname{WF}(\operatorname{Op}(a) T) \subseteq K \times F` for every
distribution {lean}`T` on $`\mathbb{R}^n`. -/
theorem waveFrontSet_quantizeDistribution_subset_prod_of_isSmoothing_sub
    (ha : a.HasNearDiagonalKernel R) {b : Symbol n ℂ ℂ m} (hab : (a - b).IsSmoothing)
    {K F : Set (CoordinateSpace n)} (hK : IsClosed K) (hF : IsClosed F)
    (hFcone : ∀ t : ℝ, 0 < t → ∀ η ∈ F, t • η ∈ F) (hb : ∀ p ∉ K ×ˢ F, b.coefficient p = 0)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    (quantizeDistribution ha T).waveFrontSet ⊆ K ×ˢ F := by
  rintro ⟨x, ξ⟩ hp
  by_contra hxξ
  rcases not_and_or.1 (mem_prod.not.1 hxξ) with hx | hξ
  · exact notMem_waveFrontSet_quantizeDistribution_of_isSmoothing_sub ha hab T
      (hK.isOpen_compl.mem_nhds hx) isOpen_univ (mem_univ ξ) (fun _ _ _ _ ↦ mem_univ _) (R' := 0)
      (fun _ hy _ _ _ ↦ hb _ fun hq ↦ hy hq.1) hp
  · exact notMem_waveFrontSet_quantizeDistribution_of_isSmoothing_sub ha hab T Filter.univ_mem
      hF.isOpen_compl hξ (forall_smul_mem_compl hFcone) (R' := 0)
      (fun _ _ _ hη _ ↦ hb _ fun hq ↦ hη hq.2) hp

/-- *The transpose of a smoothing operator is smooth.* Let {lean}`a` be a smoothing symbol whose
quantization has kernel supported within distance {lean}`R` of the diagonal. For every distribution
{lean}`T` on $`\mathbb{R}^n`, the transpose
$`D : \varphi \mapsto T (\operatorname{Re} (\operatorname{Op}(a) \varphi))` of the real part of
$`\operatorname{Op}(a)` has empty wave front set. Indeed {lean}`D` is the average of
$`\operatorname{Op}(a^*) T` and of the conjugate of $`\operatorname{Op}(a^*)` applied to the
conjugate of {lean}`T`, and the adjoint symbol $`a^*` is smoothing
({name}`TauCeti.Symbol.IsSmoothing.properAdjoint`). -/
theorem waveFrontSet_eq_empty_of_forall_apply_eq_re_quantizeTestFunctionCLM
    (ha : a.HasNearDiagonalKernel R) (has : a.IsSmoothing)
    {T D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hD : ∀ φ, D φ = T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
      (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)))) :
    D.waveFrontSet = ∅ := by
  set Q := quantizeDistribution (ha.properAdjoint (lt_add_one R))
  have hDQ : D = (2⁻¹ : ℂ) • (Q T + mapCLM (Ω := (⊤ : Opens (CoordinateSpace n)))
      Complex.conjCLE.toContinuousLinearMap
      (Q (mapCLM (Ω := (⊤ : Opens (CoordinateSpace n))) Complex.conjCLE.toContinuousLinearMap
        T))) := by
    ext φ
    rw [hD, smul_add_apply_eq_re_quantizeTestFunctionCLM]
  -- `Q` is the quantization of the smoothing adjoint symbol, so every `Q S` is smooth.
  have hQ (S : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) (x η : CoordinateSpace n) (hη : η ≠ 0) :
      (Q S).IsMicrolocallySmoothAt x η :=
    isMicrolocallySmoothAt_of_notMem_waveFrontSet trivial hη
      ((singularSupport_eq_empty_iff_waveFrontSet_eq_empty.1
        ((has.properAdjoint ha).singularSupport_quantizeDistribution_eq_empty _ S)).symm ▸
          notMem_empty _)
  refine eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_
  obtain ⟨-, hη, hnot⟩ := mem_waveFrontSet_iff.1 hp
  rw [hDQ] at hnot
  exact hnot (((hQ T p.1 p.2 hη).add (isMicrolocallySmoothAt_conj_iff.2
    (hQ _ p.1 (-p.2) (neg_ne_zero.2 hη)))).smul _)

end Symbol

end TauCeti

/-! ### Systems

A symbol $`a` with values in continuous $`\mathbb{C}`-linear maps from $`V` to $`W`, for
finite-dimensional complex inner product spaces $`V` and $`W`, whose quantization has kernel
supported within distance $`R` of the diagonal, acts on all $`V`-valued distributions on
$`\mathbb{R}^n` ({name}`TauCeti.Symbol.quantizeDistribution`). In a local frame this is how a
properly supported operator between vector bundles acts on distributional sections in a chart. Both
microlocality and microlocal elliptic regularity hold for these systems, for the wave front sets of
vector-valued distributions ({name}`Distribution.vectorWaveFrontSet`). Microlocality reduces to the
scalar case entry by entry ({name}`TauCeti.Symbol.mapCLM_quantizeDistribution_eq_sum`). Microlocal
Sobolev elliptic regularity on a conic region reduces to the statement for systems on $`H^r`,
{name (full := TauCeti.Symbol.vectorSobolevWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn)}`vectorSobolevWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn`:
a cut-off distribution $`\chi T` lies in some $`H^r(\mathbb{R}^n; V)`, and the components of
$`\operatorname{Op}(\psi a) (\chi T)` are $`\psi (\mathcal{l} \circ \operatorname{Op}(a) T)` when
$`\chi = 1` on the closed $`R`-neighbourhood of the support of $`\psi`
({name}`TauCeti.Symbol.toDistr_postcomp_quantizeSobolev_smulLeft`). Microlocal elliptic regularity
for the wave front set follows on the open region $`U \times \Gamma`, since away from $`\xi = 0` the
wave front set of each component is the closure of the union of its $`H^s` wave front sets
({name}`Distribution.vectorWaveFrontSet_inter_subset_of_forall_vectorSobolevWaveFrontSet`).

Elliptic test operators for systems are built as in the scalar case, from a microlocal cutoff $`c_0`
which is a scalar multiple of the identity. Each component
$`\mathcal{l} \circ \operatorname{Op}(c) T` is a sum of scalar operators, with the entries of $`c`
as symbols, applied to the frame components of $`T`
({name}`TauCeti.Symbol.mapCLM_quantizeDistribution_eq_sum`); each of them is smooth where $`T` is,
and where the entries of $`c_0` vanish conically. -/

namespace TauCeti

namespace Symbol

open Distribution Set Metric
open scoped Topology

variable {n : ℕ} {m R R' : ℝ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [CompleteSpace W] [FiniteDimensional ℂ W] {a : Symbol n V W m}

/-- *Microlocality of properly supported systems.* For a symbol {lean}`a` with values in
{lean}`V →L[ℂ] W` whose quantization has kernel supported within distance {lean}`R` of the diagonal,
and every {lean}`V`-valued distribution {lean}`T` on $`\mathbb{R}^n`,
$`\operatorname{WF}(\operatorname{Op}(a) T) \subseteq \operatorname{WF}(T)`, for the wave front sets
of vector-valued distributions. -/
theorem vectorWaveFrontSet_quantizeDistribution_subset (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    (quantizeDistribution ha T).vectorWaveFrontSet ⊆ T.vectorWaveFrontSet := by
  intro p hp
  obtain ⟨ℓ, hp⟩ := mem_vectorWaveFrontSet_iff.1 hp
  rw [mapCLM_quantizeDistribution_eq_sum ha (Module.finBasis ℂ V) ℓ] at hp
  obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 (waveFrontSet_sum_subset _ _ hp)
  exact waveFrontSet_mapCLM_subset_vectorWaveFrontSet _ _
    (waveFrontSet_quantizeDistribution_subset _ _ hj)

/-- *Properly supported systems are smooth off the conic support of their symbol, up to a smoothing
symbol.* Let {lean}`a` be a symbol with values in {lean}`V →L[ℂ] W` whose quantization has kernel
supported within distance {lean}`R` of the diagonal, and let $`a - b` be smoothing for a symbol
{lean}`b` which vanishes outside $`K \times F`, for a closed set {lean}`K` of positions and a closed
cone {lean}`F` of frequencies. Then
$`\operatorname{WF}(\operatorname{Op}(a) T) \subseteq K \times F` for every {lean}`V`-valued
distribution {lean}`T` on $`\mathbb{R}^n`. -/
theorem vectorWaveFrontSet_quantizeDistribution_subset_prod_of_isSmoothing_sub
    (ha : a.HasNearDiagonalKernel R) {b : Symbol n V W m} (hab : (a - b).IsSmoothing)
    {K F : Set (CoordinateSpace n)} (hK : IsClosed K) (hF : IsClosed F)
    (hFcone : ∀ t : ℝ, 0 < t → ∀ η ∈ F, t • η ∈ F) (hb : ∀ p ∉ K ×ˢ F, b.coefficient p = 0)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    (quantizeDistribution ha T).vectorWaveFrontSet ⊆ K ×ˢ F := by
  intro p hp
  -- A component `ℓ ∘ Op(a) T` is a sum of scalar operators, whose symbols are the entries of `a`,
  -- applied to the frame components of `T`.
  obtain ⟨ℓ, hp⟩ := mem_vectorWaveFrontSet_iff.1 hp
  set e := Module.finBasis ℂ V
  rw [mapCLM_quantizeDistribution_eq_sum ha e ℓ] at hp
  obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 (waveFrontSet_sum_subset _ _ hp)
  -- Each entry differs by a smoothing symbol from the corresponding entry of `b`.
  exact waveFrontSet_quantizeDistribution_subset_prod_of_isSmoothing_sub _
    (b := b.map (entryMap ℓ (e j))) (by simpa using hab.map (entryMap ℓ (e j))) hK hF hFcone
    (fun q hq ↦ by rw [coefficient_map, hb q hq, map_zero]) _ hj

/-- *Microlocal Sobolev elliptic regularity of properly supported systems on a conic region.* Let
{lean}`a` be a symbol of order {lean}`m` with values in {lean}`V →L[ℂ] W` whose quantization has
kernel supported within distance {lean}`R` of the diagonal, and which is elliptic on the points
$`(x, \xi)` with $`x \in U`, $`\xi \in \Gamma` and $`\|\xi\| \ge R'`, for an open set {lean}`U` and
an open cone {lean}`Γ`. Then for every {lean}`V`-valued distribution {lean}`T` on $`\mathbb{R}^n`,
$`\operatorname{WF}_{s + m}(T) \cap (U \times \Gamma) \subseteq \operatorname{WF}_s(\operatorname{Op}(a) T)`,
for the $`H^s` wave front sets of vector-valued distributions. No a priori regularity of {lean}`T`
is assumed. -/
theorem vectorSobolevWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn
    (ha : a.HasNearDiagonalKernel R) (s : ℝ) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V))
    {U Γ : Set (CoordinateSpace n)} (hU : IsOpen U) (hΓ : IsOpen Γ)
    (hcone : ∀ r : ℝ, 0 < r → ∀ η ∈ Γ, r • η ∈ Γ)
    (hell : a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R' ≤ ‖p.2‖}) :
    T.vectorSobolevWaveFrontSet (s + m) ∩ U ×ˢ Γ ⊆
      (quantizeDistribution ha T).vectorSobolevWaveFrontSet s := by
  rintro ⟨x, ξ⟩ ⟨hp, hx, hξ⟩
  -- A cutoff `ψ` equal to `1` on an open neighbourhood `O` of `x`, and a cutoff `χ` equal to `1`
  -- on the closed `R`-neighbourhood of the support of `ψ`.
  obtain ⟨ψ, O, hO, hxO, hψO, -⟩ := TestFunction.exists_eqOn_one_tsupport_subset (n := ⊤)
    (𝕜 := ℂ) (Ω := ⊤) Filter.univ_mem (mem_univ x)
  obtain ⟨χ, hχ1, -⟩ :=
    TestFunction.exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) (Ω := ⊤)
      (ψ.hasCompactSupport.isCompact.cthickening (r := R)) Filter.univ_mem (by simp)
  have hχψ (y : CoordinateSpace n) (hy : y ∈ cthickening R (tsupport ψ)) : χ y = 1 :=
    hχ1.self_of_nhdsSet y hy
  have hOψ : O ⊆ tsupport ψ := fun y hy ↦ subset_tsupport _ (by simp [hψO hy])
  -- Some `u ∈ H^r(ℝⁿ; V)` has the cut-off coordinates `χ (c_j ∘ T)`, so it agrees with `T` on
  -- `O` and is not `H^{s + m}` at `(x, ξ)`.
  set b := Module.finBasis ℂ V
  obtain ⟨r, u, hu⟩ := exists_toDistr_postcomp_coord_eq_cutoffTempered b T χ
  have hpu : (x, ξ) ∈ (toDistribution ⊤ u.toDistr).vectorSobolevWaveFrontSet (s + m) := by
    rw [vectorSobolevWaveFrontSet_eq_iUnion_basis _ b] at hp ⊢
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    refine mem_iUnion.2 ⟨j, ?_⟩
    rw [← BesselPotentialSpace.toDistribution_toDistr_postcomp, hu j]
    exact (mem_sobolevWaveFrontSet_iff_of_isVanishingOn_sub hO hxO
      (isVanishingOn_sub_toDistribution_cutoffTempered _ fun y hy ↦
        hχψ y (self_subset_cthickening _ (hOψ hy)))).1 hj
  -- `ψ a` agrees with `a` on `O`, so it is elliptic on `(U ∩ O) × Γ` at large frequencies, and the
  -- statement on `H^r` puts `(x, ξ)` in the `H^s` wave front set of `Op(ψ a) u`.
  have hb := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  have hellb : (smulLeft ψ.contDiff a).IsEllipticOn
      {q | q.1 ∈ U ∩ O ∧ q.2 ∈ Γ ∧ R' ≤ ‖q.2‖} :=
    (hell.mono (S' := {q | q.1 ∈ U ∩ O ∧ q.2 ∈ Γ ∧ R' ≤ ‖q.2‖})
      fun _ hq ↦ ⟨hq.1.1, hq.2⟩).congr rfl fun q hq ↦ by
      rw [coefficient_smulLeft, hψO hq.1.2, Pi.one_apply, one_smul]
  obtain ⟨ℓ, hℓ⟩ := mem_vectorSobolevWaveFrontSet_iff.1
    (vectorSobolevWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn hb s r
      u (hU.inter hO) hΓ hcone hellb ⟨hpu, ⟨hx, hxO⟩, hξ⟩)
  -- The component of `Op(ψ a) u` along `ℓ` is `ψ (ℓ ∘ Op(a) T)`, which agrees with `ℓ ∘ Op(a) T`
  -- on `O`.
  rw [← BesselPotentialSpace.toDistribution_toDistr_postcomp,
    toDistr_postcomp_quantizeSobolev_smulLeft b ha hχψ T u hu ℓ] at hℓ
  exact sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet _ ℓ _
    ((mem_sobolevWaveFrontSet_iff_of_isVanishingOn_sub hO hxO
      (isVanishingOn_sub_toDistribution_cutoffTempered _ fun y hy ↦ hψO hy)).2 hℓ)

/-- *Microlocal elliptic regularity of properly supported systems on a conic region.* Let {lean}`a`
be a symbol with values in {lean}`V →L[ℂ] W` whose quantization has kernel supported within distance
{lean}`R` of the diagonal, and which is elliptic on the points $`(x, \xi)` with $`x \in U`,
$`\xi \in \Gamma` and $`\|\xi\| \ge R'`, for an open set {lean}`U` and an open cone {lean}`Γ`. Then
$`\operatorname{Op}(a)` keeps every singularity in $`U \times \Gamma` of a {lean}`V`-valued
distribution {lean}`T` on $`\mathbb{R}^n`:
$`\operatorname{WF}(T) \cap (U \times \Gamma) \subseteq \operatorname{WF}(\operatorname{Op}(a) T)`.
No a priori regularity of {lean}`T` is assumed, and the symbol needs neither compact spatial support
nor estimates uniform in the position. -/
theorem vectorWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V))
    {U Γ : Set (CoordinateSpace n)} (hU : IsOpen U) (hΓ : IsOpen Γ)
    (hcone : ∀ s : ℝ, 0 < s → ∀ η ∈ Γ, s • η ∈ Γ)
    (hell : a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R' ≤ ‖p.2‖}) :
    T.vectorWaveFrontSet ∩ U ×ˢ Γ ⊆ (quantizeDistribution ha T).vectorWaveFrontSet :=
  vectorWaveFrontSet_inter_subset_of_forall_vectorSobolevWaveFrontSet (hU.prod hΓ) m fun s ↦
    vectorSobolevWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn ha s T hU hΓ hcone
      hell

/-- *Microlocal elliptic regularity of properly supported systems.* For a symbol {lean}`a` with
values in {lean}`V →L[ℂ] W` whose quantization has kernel supported within distance {lean}`R` of the
diagonal, and every {lean}`V`-valued distribution {lean}`T` on $`\mathbb{R}^n`, every singularity of
{lean}`T` is a singularity of $`\operatorname{Op}(a) T` or a characteristic point of {lean}`a`:
$`\operatorname{WF}(T) \subseteq \operatorname{WF}(\operatorname{Op}(a) T) \cup \operatorname{Char}(a)`.
-/
theorem vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    T.vectorWaveFrontSet ⊆
      (quantizeDistribution ha T).vectorWaveFrontSet ∪ a.characteristicSet :=
  subset_union_characteristicSet (fun _ hp ↦ (vectorWaveFrontSet_subset _ hp).2)
    fun hU hΓ hcone _ hell ↦
      vectorWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn ha T hU hΓ hcone hell

/-- Off the characteristic set of a symbol {lean}`a` with values in {lean}`V →L[ℂ] W` whose
quantization has kernel supported within distance {lean}`R` of the diagonal, $`\operatorname{Op}(a)`
neither creates nor removes singularities:
$`\operatorname{WF}(\operatorname{Op}(a) T) \setminus \operatorname{Char}(a) = \operatorname{WF}(T) \setminus \operatorname{Char}(a)`
for every {lean}`V`-valued distribution {lean}`T` on $`\mathbb{R}^n`. -/
theorem vectorWaveFrontSet_quantizeDistribution_sdiff_characteristicSet_eq
    (ha : a.HasNearDiagonalKernel R) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    (quantizeDistribution ha T).vectorWaveFrontSet \ a.characteristicSet =
      T.vectorWaveFrontSet \ a.characteristicSet :=
  sdiff_characteristicSet_eq_of_subset (vectorWaveFrontSet_quantizeDistribution_subset ha T)
    (vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet ha T)

/-- *Microlocal elliptic regularity of properly supported systems, for real parts.* Let {lean}`a` be
a symbol with values in {lean}`V →L[ℂ] W` whose quantization has kernel supported within distance
{lean}`R` of the diagonal, {lean}`T` a {lean}`V`-valued distribution on $`\mathbb{R}^n`, and
$`\xi \ne 0` such that neither $`(x, \xi)` nor $`(x, -\xi)` is a characteristic point of {lean}`a`.
If the real parts $`\operatorname{Re} \langle w, \operatorname{Op}(a) T \rangle` of all components
of $`\operatorname{Op}(a) T` are microlocally smooth at $`(x, \xi)`, then so are the real parts
$`\operatorname{Re} \langle v, T \rangle` of all components of {lean}`T`. The real part of a
distribution is singular at $`(x, \xi)` exactly when it is singular at $`(x, -\xi)`, which is why
both covectors have to be non-characteristic. -/
theorem isMicrolocallySmoothAt_re_inner_of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0)
    (hc : (x, ξ) ∉ a.characteristicSet) (hc' : (x, -ξ) ∉ a.characteristicSet)
    (h : ∀ w : W, (mapCLM (ofRealCLM ∘L reCLM) (mapCLM ((innerSL ℂ w).restrictScalars ℝ)
      (quantizeDistribution ha T))).IsMicrolocallySmoothAt x ξ) (v : V) :
    (mapCLM (ofRealCLM ∘L reCLM)
      (mapCLM ((innerSL ℂ v).restrictScalars ℝ) T)).IsMicrolocallySmoothAt x ξ := by
  set Y := quantizeDistribution ha T
  -- The real parts are fixed by conjugation, so they are also microlocally smooth at `(x, -ξ)`.
  have hneg (w : W) : (mapCLM (ofRealCLM ∘L reCLM)
      (mapCLM ((innerSL ℂ w).restrictScalars ℝ) Y)).IsMicrolocallySmoothAt x (-ξ) :=
    (isMicrolocallySmoothAt_neg_iff_of_mapCLM_conj_eq (by ext; simp)).2 (h w)
  -- By microlocal elliptic regularity, the components of `T` are microlocally smooth at `(x, ±ξ)`.
  have hT (ζ : CoordinateSpace n) (hζ0 : ζ ≠ 0) (hζc : (x, ζ) ∉ a.characteristicSet)
      (hζY : (x, ζ) ∉ Y.vectorWaveFrontSet) :
      (mapCLM ((innerSL ℂ v).restrictScalars ℝ) T).IsMicrolocallySmoothAt x ζ :=
    isMicrolocallySmoothAt_of_notMem_waveFrontSet trivial hζ0 fun hp ↦
      (vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet ha T
        (waveFrontSet_mapCLM_subset_vectorWaveFrontSet _ T hp)).elim hζY hζc
  exact (hT ξ hξ hc (notMem_vectorWaveFrontSet_of_forall_re_inner h)).re
    (hT (-ξ) (neg_ne_zero.2 hξ) hc' (notMem_vectorWaveFrontSet_of_forall_re_inner hneg))

/-! ### Systems on the Sobolev scale

The $`H^s` order shift of properly supported systems reduces to the scalar case entry by entry, as
microlocality does. Microlocal Sobolev elliptic regularity follows from its form on conic regions,
{forward}`TauCeti.Symbol.vectorSobolevWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn`.
-/

/-- *Properly supported systems lose their order microlocally.* For a symbol {lean}`a` of order
{lean}`m` with values in {lean}`V →L[ℂ] W` whose quantization has kernel supported within distance
{lean}`R` of the diagonal, and every {lean}`V`-valued distribution {lean}`T` on $`\mathbb{R}^n`,
$`\operatorname{WF}_{s - m}(\operatorname{Op}(a) T) \subseteq \operatorname{WF}_s(T)`, for the
$`H^s` wave front sets of vector-valued distributions. -/
theorem vectorSobolevWaveFrontSet_quantizeDistribution_subset (ha : a.HasNearDiagonalKernel R)
    (s : ℝ) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    (quantizeDistribution ha T).vectorSobolevWaveFrontSet (s - m) ⊆
      T.vectorSobolevWaveFrontSet s := by
  intro p hp
  obtain ⟨ℓ, hp⟩ := mem_vectorSobolevWaveFrontSet_iff.1 hp
  rw [mapCLM_quantizeDistribution_eq_sum ha (Module.finBasis ℂ V) ℓ] at hp
  obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 (sobolevWaveFrontSet_sum_subset _ _ _ hp)
  exact sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet _ _ _
    (sobolevWaveFrontSet_quantizeDistribution_subset _ s _ hj)

/-- *Properly supported systems lose their order locally.* For a symbol {lean}`a` of order {lean}`m`
with values in {lean}`V →L[ℂ] W` whose quantization has kernel supported within distance {lean}`R`
of the diagonal, and every {lean}`V`-valued distribution {lean}`T` on $`\mathbb{R}^n`,
$`\operatorname{Op}(a) T` is $`H^{s - m}` near every point near which {lean}`T` is $`H^s`:
$`\operatorname{singsupp}_{s - m}(\operatorname{Op}(a) T) \subseteq \operatorname{singsupp}_s(T)`.
-/
theorem vectorSobolevSingularSupport_quantizeDistribution_subset (ha : a.HasNearDiagonalKernel R)
    (s : ℝ) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    (quantizeDistribution ha T).vectorSobolevSingularSupport (s - m) ⊆
      T.vectorSobolevSingularSupport s := by
  rw [← fst_image_vectorSobolevWaveFrontSet, ← fst_image_vectorSobolevWaveFrontSet]
  exact image_mono (vectorSobolevWaveFrontSet_quantizeDistribution_subset ha s T)

/-- *Microlocal Sobolev elliptic regularity of properly supported systems.* For a symbol {lean}`a`
of order {lean}`m` with values in {lean}`V →L[ℂ] W` whose quantization has kernel supported within
distance {lean}`R` of the diagonal, and every {lean}`V`-valued distribution {lean}`T` on
$`\mathbb{R}^n`,
$`\operatorname{WF}_{s + m}(T) \subseteq \operatorname{WF}_s(\operatorname{Op}(a) T) \cup \operatorname{Char}(a)`.
-/
theorem vectorSobolevWaveFrontSet_subset_quantizeDistribution_union_characteristicSet
    (ha : a.HasNearDiagonalKernel R) (s : ℝ) (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    T.vectorSobolevWaveFrontSet (s + m) ⊆
      (quantizeDistribution ha T).vectorSobolevWaveFrontSet s ∪ a.characteristicSet :=
  subset_union_characteristicSet (fun _ hp ↦ (vectorSobolevWaveFrontSet_subset _ _ hp).2)
    fun hU hΓ hcone _ hell ↦
      vectorSobolevWaveFrontSet_inter_subset_quantizeDistribution_of_isEllipticOn ha s T hU hΓ
        hcone hell

/-- *Microlocal Sobolev elliptic regularity of properly supported systems, for real parts.* Let
{lean}`a` be a symbol of order {lean}`m` with values in {lean}`V →L[ℂ] W` whose quantization has
kernel supported within distance {lean}`R` of the diagonal, {lean}`T` a {lean}`V`-valued
distribution on $`\mathbb{R}^n`, and $`\xi \ne 0` such that neither $`(x, \xi)` nor $`(x, -\xi)` is
a characteristic point of {lean}`a`. If the real parts
$`\operatorname{Re} \langle w, \operatorname{Op}(a) T \rangle` of all components of
$`\operatorname{Op}(a) T` are microlocally $`H^s` at $`(x, \xi)`, then the real parts
$`\operatorname{Re} \langle v, T \rangle` of all components of {lean}`T` are microlocally
$`H^{s + m}` there. -/
theorem isMicrolocallySobolevAt_re_inner_of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0)
    (hc : (x, ξ) ∉ a.characteristicSet) (hc' : (x, -ξ) ∉ a.characteristicSet) {s : ℝ}
    (h : ∀ w : W, (mapCLM (ofRealCLM ∘L reCLM) (mapCLM ((innerSL ℂ w).restrictScalars ℝ)
      (quantizeDistribution ha T))).IsMicrolocallySobolevAt s x ξ) (v : V) :
    (mapCLM (ofRealCLM ∘L reCLM)
      (mapCLM ((innerSL ℂ v).restrictScalars ℝ) T)).IsMicrolocallySobolevAt (s + m) x ξ := by
  set Y := quantizeDistribution ha T
  -- The real parts are fixed by conjugation, so they are also microlocally `H^s` at `(x, -ξ)`.
  have hneg (w : W) : (mapCLM (ofRealCLM ∘L reCLM)
      (mapCLM ((innerSL ℂ w).restrictScalars ℝ) Y)).IsMicrolocallySobolevAt s x (-ξ) :=
    (isMicrolocallySobolevAt_neg_iff_of_mapCLM_conj_eq (by ext; simp)).2 (h w)
  -- By microlocal elliptic regularity, the components of `T` are microlocally `H^{s + m}` at
  -- `(x, ±ξ)`.
  have hT (ζ : CoordinateSpace n) (hζ0 : ζ ≠ 0) (hζc : (x, ζ) ∉ a.characteristicSet)
      (hζY : (x, ζ) ∉ Y.vectorSobolevWaveFrontSet s) :
      (mapCLM ((innerSL ℂ v).restrictScalars ℝ) T).IsMicrolocallySobolevAt (s + m) x ζ :=
    not_not.1 fun hn ↦
      (vectorSobolevWaveFrontSet_subset_quantizeDistribution_union_characteristicSet ha s T
        (sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet _ _ T
          (mem_sobolevWaveFrontSet_iff.2 ⟨trivial, hζ0, hn⟩))).elim hζY hζc
  exact (hT ξ hξ hc (notMem_vectorSobolevWaveFrontSet_of_forall_re_inner h)).re
    (hT (-ξ) (neg_ne_zero.2 hξ) hc' (notMem_vectorSobolevWaveFrontSet_of_forall_re_inner hneg))

/-- *Elliptic test operators for systems, microlocalized uniformly.* Let {lean}`K` be a compact set
inside an open set {lean}`U` of positions, and {lean}`F` a closed cone inside an open cone {lean}`Γ`
of frequencies, in the sense that every nonzero $`\xi \in F` lies in {lean}`Γ`. For every
$`\varepsilon > 0` there is a classical symbol $`c` of order $`0` with values in {lean}`V →L[ℂ] V`,
whose quantization has kernel supported within distance {lean}`ε` of the diagonal and whose
principal symbol is the identity over $`K \times F`, such that
$`\operatorname{WF}(\operatorname{Op}(c) T) \subseteq U \times \Gamma` for every {lean}`V`-valued
distribution $`T` on $`\mathbb{R}^n`.

The symbol $`c` is a microlocal cutoff living in a conic neighbourhood of $`K \times F` inside
$`U \times \Gamma` ({name}`TauCeti.ClassicalSymbol.exists_microlocalCutoff`), changed by a smoothing
symbol to make it properly supported; it does not depend on $`T`. -/
theorem exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_subset
    {K U F Γ : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hF : IsClosed F) (hFcone : ∀ t : ℝ, 0 < t → ∀ ξ ∈ F, t • ξ ∈ F) (hΓ : IsOpen Γ)
    (hΓcone : ∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ, t • ξ ∈ Γ) (hFΓ : ∀ ξ ∈ F, ξ ≠ 0 → ξ ∈ Γ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (c : ClassicalSymbol n V V 0) (hc : c.toSymbol.HasNearDiagonalKernel ε),
      (∀ x ∈ K, ∀ ξ ∈ F, ξ ≠ 0 →
        c.principal.coefficient (x, ξ) = ContinuousLinearMap.id ℂ V) ∧
      ∀ T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V),
        (quantizeDistribution hc T).vectorWaveFrontSet ⊆ U ×ˢ Γ := by
  -- A microlocal cutoff `c₀`, the identity over `K × F` and living in `L × G ⊆ U × Γ`, and a
  -- properly supported `c` differing from it by a smoothing symbol.
  obtain ⟨c₀, -, hc₀1, -, L, G, hL, hLU, hG, hGcone, hGΓ, hc₀0⟩ :=
    ClassicalSymbol.exists_microlocalCutoff (V := V) hK hU hKU hF hFcone hΓ hΓcone hFΓ
  obtain ⟨c, hcs, hc⟩ := exists_isSmoothing_sub_and_hasNearDiagonalKernel c₀.toSymbol hε
  -- `c` is the symbol of the classical symbol `c₀ + (c - c₀)`, which has the principal symbol of
  -- `c₀`.
  obtain ⟨c', rfl, hc'₀⟩ : ∃ c' : ClassicalSymbol n V V 0, c'.toSymbol = c ∧
      ∀ z, c'.principal.coefficient z = c₀.principal.coefficient z :=
    ⟨c₀ + ClassicalSymbol.ofIsSmoothing _ hcs, by simp, fun z ↦ by simp⟩
  refine ⟨c', hc, fun x hx ξ hξ hξ0 ↦ by rw [hc'₀, hc₀1 x hx ξ hξ hξ0], fun T ⟨x, ξ⟩ hp ↦ ?_⟩
  -- `Op(c) T` is singular only over the conic support `L × G` of `c₀`, which lies in `U × Γ`.
  obtain ⟨hx, hξ⟩ := vectorWaveFrontSet_quantizeDistribution_subset_prod_of_isSmoothing_sub hc hcs
    hL.isClosed hG hGcone
    (fun q hq ↦ by_contra fun h ↦ hq ⟨(hc₀0 _ _ h).1, (hc₀0 _ _ h).2.1⟩) T hp
  exact ⟨hLU hx, hGΓ ξ hξ (vectorWaveFrontSet_subset _ hp).2⟩

/-- *Elliptic test operators for systems, uniformly.* Let {lean}`K` be a compact set inside an open
set {lean}`U` of positions, and {lean}`F` a closed cone inside an open cone {lean}`Γ` of
frequencies, in the sense that every nonzero $`\xi \in F` lies in {lean}`Γ`. For every
$`\varepsilon > 0` there is a classical symbol $`c` of order $`0` with values in {lean}`V →L[ℂ] V`,
whose quantization has kernel supported within distance {lean}`ε` of the diagonal and whose
principal symbol is the identity over $`K \times F`, such that $`\operatorname{Op}(c) T` has empty
wave front set for every {lean}`V`-valued distribution $`T` on $`\mathbb{R}^n` without singularities
over $`U \times \Gamma`. The symbol $`c` does not depend on $`T`. -/
theorem exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_eq_empty
    {K U F Γ : Set (CoordinateSpace n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hF : IsClosed F) (hFcone : ∀ t : ℝ, 0 < t → ∀ ξ ∈ F, t • ξ ∈ F) (hΓ : IsOpen Γ)
    (hΓcone : ∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ, t • ξ ∈ Γ) (hFΓ : ∀ ξ ∈ F, ξ ≠ 0 → ξ ∈ Γ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (c : ClassicalSymbol n V V 0) (hc : c.toSymbol.HasNearDiagonalKernel ε),
      (∀ x ∈ K, ∀ ξ ∈ F, ξ ≠ 0 →
        c.principal.coefficient (x, ξ) = ContinuousLinearMap.id ℂ V) ∧
      ∀ T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V),
        (∀ x ∈ U, ∀ ξ ∈ Γ, (x, ξ) ∉ T.vectorWaveFrontSet) →
          (quantizeDistribution hc T).vectorWaveFrontSet = ∅ := by
  obtain ⟨c, hc, hc1, hcT⟩ :=
    exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_subset (V := V) hK hU hKU
      hF hFcone hΓ hΓcone hFΓ hε
  -- `Op` does not enlarge wave front sets, and `WF(Op(c) T)` lies in `U × Γ`.
  refine ⟨c, hc, hc1, fun T hT ↦ eq_empty_iff_forall_notMem.2 fun ⟨x, ξ⟩ hp ↦ ?_⟩
  obtain ⟨hx, hξ⟩ := hcT T hp
  exact hT x hx ξ hξ (vectorWaveFrontSet_quantizeDistribution_subset hc T hp)

/-- *Elliptic test operators detect regular covectors of systems.* If a {lean}`V`-valued
distribution {lean}`T` on $`\mathbb{R}^n` is smooth at $`(x_0, \xi_0)`, then for every
$`\varepsilon > 0` some symbol $`c` of order $`0` with values in {lean}`V →L[ℂ] V`, whose
quantization has kernel supported within distance {lean}`ε` of the diagonal and which is not
characteristic at $`(x_0, \xi_0)`, makes $`\operatorname{Op}(c) T` smooth. -/
theorem exists_notMem_characteristicSet_and_vectorWaveFrontSet_quantizeDistribution_eq_empty
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) {x₀ ξ₀ : CoordinateSpace n}
    (hT : (x₀, ξ₀) ∉ T.vectorWaveFrontSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Symbol n V V 0) (hc : c.HasNearDiagonalKernel ε), (x₀, ξ₀) ∉ c.characteristicSet ∧
      (quantizeDistribution hc T).vectorWaveFrontSet = ∅ := by
  -- An open neighbourhood `U` of `x₀` and an open cone `Γ` on which `T` is smooth, and a closed
  -- cone `F ⊆ Γ` containing `ξ₀`; at the zero frequency take `Γ = ∅` and `F = {0}`.
  obtain ⟨U, Γ, F, hU, hx₀, hΓ, hΓcone, hF, hFcone, hFΓ, hξ₀, hUΓ⟩ :
      ∃ U Γ F : Set (CoordinateSpace n), IsOpen U ∧ x₀ ∈ U ∧ IsOpen Γ ∧
        (∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ, t • ξ ∈ Γ) ∧ IsClosed F ∧
        (∀ t : ℝ, 0 < t → ∀ ξ ∈ F, t • ξ ∈ F) ∧ (∀ ξ ∈ F, ξ ≠ 0 → ξ ∈ Γ) ∧ ξ₀ ∈ F ∧
        ∀ x ∈ U, ∀ ξ ∈ Γ, (x, ξ) ∉ T.vectorWaveFrontSet := by
    rcases eq_or_ne ξ₀ 0 with rfl | hξ₀
    · exact ⟨univ, ∅, {0}, isOpen_univ, mem_univ _, isOpen_empty, by simp, isClosed_singleton,
        by simp, by simp, rfl, by simp⟩
    obtain ⟨U, Γ, hU, hx₀, -, hΓ, hξ₀Γ, hcone, hUΓ⟩ :=
      exists_isOpen_cone_forall_notMem_vectorWaveFrontSet trivial hξ₀ hT
    obtain ⟨F, Γ', hF, hFcone, hFΓ, -, hξ₀Γ', -, hΓ'F⟩ :=
      hΓ.exists_isOpen_cone_subset_isClosed_cone hcone hξ₀Γ
    exact ⟨U, Γ, F, hU, hx₀, hΓ, hcone, hF, hFcone, hFΓ, hΓ'F hξ₀Γ', hUΓ⟩
  obtain ⟨c, hc, hc1, hcT⟩ :=
    exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_eq_empty (V := V)
      isCompact_singleton hU (singleton_subset_iff.2 hx₀) hF hFcone hΓ hΓcone hFΓ hε
  refine ⟨c.toSymbol, hc, fun h ↦ ?_, hcT T hUΓ⟩
  obtain ⟨hξ₀0, hinv⟩ := ClassicalSymbol.mem_characteristicSet_toSymbol_iff.1 h
  exact hinv (by rw [hc1 x₀ rfl ξ₀ hξ₀ hξ₀0]; exact ⟨ContinuousLinearEquiv.refl ℂ V, rfl⟩)

/-- *The wave front set of a system by elliptic test operators.* For a {lean}`V`-valued distribution
{lean}`T` on $`\mathbb{R}^n`, the covector $`(x_0, \xi_0)` lies outside $`\operatorname{WF}(T)` if
and only if some symbol $`c` of order $`0` with values in {lean}`V →L[ℂ] V`, whose quantization has
kernel supported near the diagonal and which is not characteristic at $`(x_0, \xi_0)`, makes
$`\operatorname{Op}(c) T` smooth. -/
theorem notMem_vectorWaveFrontSet_iff_exists_quantizeDistribution
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) {x₀ ξ₀ : CoordinateSpace n} :
    (x₀, ξ₀) ∉ T.vectorWaveFrontSet ↔
      ∃ (c : Symbol n V V 0) (R : ℝ) (hc : c.HasNearDiagonalKernel R),
        (x₀, ξ₀) ∉ c.characteristicSet ∧ (quantizeDistribution hc T).vectorWaveFrontSet = ∅ := by
  refine ⟨fun hT ↦ ?_, fun ⟨c, R, hc, hchar, hWF⟩ hp ↦ ?_⟩
  · obtain ⟨c, hc, h⟩ :=
      exists_notMem_characteristicSet_and_vectorWaveFrontSet_quantizeDistribution_eq_empty T hT
        one_pos
    exact ⟨c, 1, hc, h⟩
  · simpa [hWF, hchar] using
      vectorWaveFrontSet_subset_quantizeDistribution_union_characteristicSet hc T hp

/-- *The wave front set of a system as an intersection of characteristic sets.* For a
{lean}`V`-valued distribution {lean}`T` on $`\mathbb{R}^n`, $`\operatorname{WF}(T)` is the
intersection of the characteristic sets of the symbols $`c` of order $`0` with values in
{lean}`V →L[ℂ] V` whose quantization has kernel supported near the diagonal and for which
$`\operatorname{Op}(c) T` has empty wave front set. -/
theorem vectorWaveFrontSet_eq_iInter_characteristicSet
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)) :
    T.vectorWaveFrontSet = ⋂ (c : Symbol n V V 0) (R : ℝ) (hc : c.HasNearDiagonalKernel R)
      (_ : (quantizeDistribution hc T).vectorWaveFrontSet = ∅), c.characteristicSet := by
  ext ⟨x, ξ⟩
  simp only [mem_iInter]
  refine ⟨fun hp c R hc hWF ↦ ?_, fun h ↦ by_contra fun hp ↦ ?_⟩
  · by_contra hchar
    exact (notMem_vectorWaveFrontSet_iff_exists_quantizeDistribution T).2 ⟨c, R, hc, hchar, hWF⟩
      hp
  · obtain ⟨c, R, hc, hchar, hWF⟩ :=
      (notMem_vectorWaveFrontSet_iff_exists_quantizeDistribution T).1 hp
    exact hchar (h c R hc hWF)

/-- *Elliptic test operators detect regular covectors.* If a distribution {lean}`T` on
$`\mathbb{R}^n` is microlocally smooth at $`(x_0, \xi_0)`, then for every $`\varepsilon > 0` there
is a symbol $`c` of order $`0` whose quantization has kernel supported within distance {lean}`ε` of
the diagonal, not characteristic at $`(x_0, \xi_0)`, such that $`\operatorname{Op}(c) T` has empty
wave front set. This is the case $`V = \mathbb{C}` of the statement for systems. -/
theorem exists_notMem_characteristicSet_and_waveFrontSet_quantizeDistribution_eq_empty
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) {x₀ ξ₀ : CoordinateSpace n}
    (hT : (x₀, ξ₀) ∉ T.waveFrontSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Symbol n ℂ ℂ 0) (hc : c.HasNearDiagonalKernel ε), (x₀, ξ₀) ∉ c.characteristicSet ∧
      (quantizeDistribution hc T).waveFrontSet = ∅ := by
  simpa only [vectorWaveFrontSet_eq_waveFrontSet] using
    exists_notMem_characteristicSet_and_vectorWaveFrontSet_quantizeDistribution_eq_empty T
      (by rwa [vectorWaveFrontSet_eq_waveFrontSet]) hε

/-- *The wave front set by elliptic test operators.* For a distribution {lean}`T` on
$`\mathbb{R}^n`, the covector $`(x_0, \xi_0)` lies outside $`\operatorname{WF}(T)` if and only if
some symbol $`c` of order $`0` whose quantization has kernel supported near the diagonal, not
characteristic at $`(x_0, \xi_0)`, gives $`\operatorname{Op}(c) T` empty wave front set. -/
theorem notMem_waveFrontSet_iff_exists_quantizeDistribution
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) {x₀ ξ₀ : CoordinateSpace n} :
    (x₀, ξ₀) ∉ T.waveFrontSet ↔
      ∃ (c : Symbol n ℂ ℂ 0) (R : ℝ) (hc : c.HasNearDiagonalKernel R),
        (x₀, ξ₀) ∉ c.characteristicSet ∧ (quantizeDistribution hc T).waveFrontSet = ∅ := by
  simpa only [vectorWaveFrontSet_eq_waveFrontSet] using
    notMem_vectorWaveFrontSet_iff_exists_quantizeDistribution T (x₀ := x₀) (ξ₀ := ξ₀)

/-- *The wave front set as an intersection of characteristic sets.* For a distribution {lean}`T` on
$`\mathbb{R}^n`, $`\operatorname{WF}(T)` is the intersection of the characteristic sets of the
symbols $`c` of order $`0` whose quantization has kernel supported near the diagonal and for which
$`\operatorname{Op}(c) T` has empty wave front set. -/
theorem waveFrontSet_eq_iInter_characteristicSet (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    T.waveFrontSet = ⋂ (c : Symbol n ℂ ℂ 0) (R : ℝ) (hc : c.HasNearDiagonalKernel R)
      (_ : (quantizeDistribution hc T).waveFrontSet = ∅), c.characteristicSet := by
  simpa only [vectorWaveFrontSet_eq_waveFrontSet] using
    vectorWaveFrontSet_eq_iInter_characteristicSet T

end Symbol

end TauCeti
