/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- This import is public: `TestFunction` supplies `𝓓(Ω, ℝ)`, `Opens`, `lineDeriv`,
-- `LocallyIntegrableOn` and the Bochner integral `∫ … ∂μ` appearing in every statement below.
public import Mathlib.Analysis.Distribution.TestFunction
-- The next two imports are private: integration by parts is used only to prove that a classical
-- derivative is a weak one, and the injectivity of locally integrable functions into distributions
-- only to prove uniqueness, so downstream importers pay for neither.
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.Distribution
-- This import is private: `locallyIntegrableOn_finsetSum` is used only inside the proof of
-- `HasWeakFDerivOn.locallyIntegrableOn_deriv`.
import TauCeti.MeasureTheory.Function.LocallyIntegrable
-- This import is private: the inverse Riesz map `toDualSymmL` is used only inside the proof of
-- `HasWeakFDerivOn.locallyIntegrableOn_gradient`.
import TauCeti.Analysis.InnerProductSpace.Dual
-- This import is public: directional derivatives of test functions vanish off their support
-- (`TauCeti.lineDeriv_of_notMem_tsupport`), which the files building on this one also use.
public import TauCeti.Analysis.Calculus.LineDeriv.Basic
-- This import is public: `Gradient` supplies the `∇` of the weak derivative of a test function
-- below, together with the Riesz correspondence `innerSL` in which that statement is phrased.
public import Mathlib.Analysis.Calculus.Gradient.Basic
-- This import is public: `Module.Basis` appears in the hypothesis of
-- `Module.Basis.hasWeakFDerivOn_of_forall`.
public import Mathlib.LinearAlgebra.Basis.Defs
-- This import is private: the standard orthonormal basis is used only inside the proof of
-- `HasWeakLineDerivOn.integral_inner_lineDeriv_eq_neg`.
import Mathlib.Analysis.InnerProductSpace.PiL2
-- This import is private: the exponent comparison `exists_eLpNorm_le_mul_eLpNorm_of_le` is used
-- only inside the proof of `exists_forall_hasWeakFDerivOn_eLpNorm_le_of_le`.
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak derivatives on an open set

The Sobolev spaces $`W^{k,p}(\Omega)` of a domain
({name (scope := "TauCeti.Analysis.Sobolev.W1p.Basic")}`TauCeti.W1p`,
{name (scope := "TauCeti.Analysis.Sobolev.Wkp.Basic")}`TauCeti.Wkp`) are built out of _weak_
derivatives, rather than out of Mathlib's whole-space Bessel-potential scale. This file supplies the
underlying differentiation notion: for an open set $`\Omega` in a real normed space $`E`, a measure
$`\mu` on $`E`, functions $`u, u' : E \to F` and a direction $`v : E`,

{forward}`TauCeti.HasWeakLineDerivOn` applied to $`\mu`, $`\Omega`, $`u`, $`u'` and $`v`

says that the codomain $`F` is complete, that $`u` and $`u'` are locally integrable on $`\Omega`,
and that

$`\int (\partial_v \varphi) \cdot u \, d\mu = - \int \varphi \cdot u' \, d\mu`

for every test function $`\varphi \in \mathcal{D}(\Omega, \mathbb{R})`; for the intended $`\mu`, an
additive Haar measure, this says that $`u'` represents the distributional derivative $`\partial_v u`
on $`\Omega` (see _The measure_ below). The bundled test-function type {name}`TestFunction` of
{module}`Mathlib.Analysis.Distribution.TestFunction` is the class of admissible $`\varphi`, so the
test objects are exactly the distributional ones; {forward}`TauCeti.hasWeakLineDerivOn_iff` restates
the identity in terms of unbundled smooth compactly supported functions when that is more
convenient.

Assembling the directions gives {forward}`TauCeti.HasWeakFDerivOn` applied to $`\mu`, $`\Omega`,
$`u` and $`U`, for a candidate weak derivative $`U` sending each point of $`E` to a continuous
$`\mathbb{R}`-linear map $`E \to F`, the object whose $`L^p` integrability cuts out
$`W^{1,p}(\Omega)`.

Two facts make the notion usable, and both are proved here.

* *Uniqueness.* When $`E` is finite-dimensional and carries its Borel σ-algebra, two weak
  derivatives of the same function in the same direction agree almost everywhere on $`\Omega`, for
  every $`\mu` ({forward}`TauCeti.HasWeakLineDerivOn.ae_eq` and
  {forward}`TauCeti.HasWeakFDerivOn.ae_eq`). This is the fundamental lemma of the calculus of
  variations, consumed from Mathlib as the injectivity of the embedding of locally integrable
  functions into distributions ({name}`Distribution.ofFun_injective`). Finite dimension cannot be
  dropped: in infinite dimension every test function is $`0`, so for a complete $`F` any two
  functions locally integrable on $`\Omega` are weak derivatives of any $`u` locally integrable on
  $`\Omega`.
* *Consistency.* For an additive Haar measure $`\mu` on a finite-dimensional $`E` with its Borel
  σ-algebra, a classical derivative that is locally integrable on $`\Omega` is a weak derivative
  ({forward}`TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt`,
  {forward}`TauCeti.hasWeakFDerivOn_of_differentiableOn`), by integration by parts.
  Differentiability alone is not enough: local integrability of $`u` and of its derivative is part
  of what it means to have a weak derivative. Local integrability of the derivative is a hypothesis
  of both theorems and of the comparison theorems
  {forward}`TauCeti.HasWeakLineDerivOn.ae_eq_lineDeriv` and
  {forward}`TauCeti.HasWeakFDerivOn.ae_eq_fderiv`. Local integrability of $`u` is a hypothesis of
  {forward}`TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt` only:
  {forward}`TauCeti.hasWeakFDerivOn_of_differentiableOn` derives it from the continuity of $`u`, and
  the comparison theorems take it from the weak derivative they are given. Together with uniqueness
  this pins the notion down: on a $`C^1` function whose derivative is locally integrable on
  $`\Omega`, the weak derivative is the classical one almost everywhere.

Nothing here assumes that $`\Omega` is bounded or that its boundary is regular: the weak derivative
is a purely interior notion, and boundary hypotheses enter only with traces and extensions.

## Local integrability

local integrability of $`u` on $`\Omega` for $`\mu` ({name}`MeasureTheory.LocallyIntegrableOn`) and
local integrability of $`u'` on $`\Omega` for $`\mu` ({name}`MeasureTheory.LocallyIntegrableOn`) are
part of the definition rather than side hypotheses on the theorems. That is the textbook statement —
a weak derivative is a relation between two members of $`L^1_{\mathrm{loc}}(\Omega)` — and in Lean
it also guards against junk values: {name}`MeasureTheory.integral` is $`0` on a function that is not
integrable, so without these conjuncts the bare integration-by-parts identity could hold merely
because its integrals take that junk value. When open sets are measurable (the instance
{name}`OpensMeasurableSpace` on $`E`, implied by the instance {name}`BorelSpace` on $`E`), local
integrability on $`\Omega` makes both integrands integrable for every test function
({name}`TestFunction.integrable_smul` and
{forward}`TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn`), so neither side of the
identity is a junk value. For an arbitrary σ-algebra on $`E` the guard is weaker: a test function
need not be measurable, and its integrals can again be junk. Mathlib guards the same corner in
{name}`TestFunction.integralAgainstBilinCLM`, which pairs against a function only when it is locally
integrable on $`\Omega` and is the zero map otherwise.

The components are projected out by {forward}`TauCeti.HasWeakLineDerivOn.completeSpace`,
{forward}`TauCeti.HasWeakLineDerivOn.locallyIntegrableOn`,
{forward}`TauCeti.HasWeakLineDerivOn.locallyIntegrableOn_deriv` and
{forward}`TauCeti.HasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul`, so a proof never
has to unfold the definition.

## The codomain

The instance {name}`CompleteSpace` on $`F` is a component of the definition, for the same reason
local integrability is. {name}`MeasureTheory.integral` is _defined_ to be $`0` on an incomplete
codomain, so for an incomplete $`F` the identity above would read $`0 = -0` and the predicate would
degenerate into local integrability of $`u` and $`u'`, making every locally integrable function a
weak derivative of every other. Carrying completeness makes the predicate say what its name claims
for every $`F`, and {forward}`TauCeti.HasWeakLineDerivOn.completeSpace` recovers the instance —
usually as {tactic}`have := h.completeSpace` — so the results that consume it, such as the
fundamental lemma of the calculus of variations behind {forward}`TauCeti.HasWeakLineDerivOn.ae_eq`,
get it from the hypothesis.

## The measure

The defining identity is _not_ the distributional derivative for an arbitrary $`\mu`, and is not
advertised as one. Integrating against $`\mu` produces the adjoint of $`\partial_v` relative to
$`\mu`: for a weighted $`\mu` equal to {name}`MeasureTheory.volume` with density $`w`
({name}`MeasureTheory.Measure.withDensity`), the identity reads
$`\partial_v (w \cdot u) = w \cdot u'` in the sense of distributions, a condition on $`u` and $`u'`
in which the weight cannot be cancelled: it constrains $`w \cdot u'`, not $`u'`, so a constant $`u`
need not have weak derivative $`0`. When $`\mu` is an additive Haar measure on a finite-dimensional
$`E` with its Borel σ-algebra, hence a positive multiple of Lebesgue measure, the identity says that
$`u'` represents $`\partial_v u` as a distribution on $`\Omega`, and that is the $`\mu` out of which
$`W^{k,p}(\Omega)` will be built. This condition is sufficient, not necessary: the relation only
sees $`\mu` on $`\Omega` (when open sets are measurable, the restriction $`\mu|_{\Omega}`
({name}`MeasureTheory.Measure.restrict`) defines the same relation as $`\mu`), so Lebesgue measure
restricted to $`\Omega = (0, 1)`, which is not translation invariant, also gives the usual weak
derivative on $`(0, 1)`.

Accordingly the instance {name}`MeasureTheory.Measure.IsAddHaarMeasure` on $`\mu` is a hypothesis of
every result below that ties the notion to the classical derivative:
{forward}`TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt`,
{forward}`TauCeti.hasWeakLineDerivOn_const`, {forward}`TauCeti.hasWeakFDerivOn_of_differentiableOn`,
{forward}`TauCeti.HasWeakLineDerivOn.ae_eq_lineDeriv` and
{forward}`TauCeti.HasWeakFDerivOn.ae_eq_fderiv`. It is carried by those results rather than built
into the definition, following Mathlib's own treatment of
{name (scope := "Mathlib.Analysis.Convolution")}`MeasureTheory.convolution`, whose definition takes
a bare $`\mu` and whose group-invariance hypotheses sit on the lemmas that need them: locality,
linearity and almost-everywhere uniqueness are true of the adjoint relation for every $`\mu`, and
stating them for a Haar measure only would weaken them for no gain.

## Main declarations

* {forward}`TauCeti.HasWeakLineDerivOn`: $`u'` is a weak derivative of $`u` in the direction $`v` on
  $`\Omega`, relative to $`\mu`.
* {forward}`TauCeti.HasWeakFDerivOn`: $`U` is a weak (Fréchet) derivative of $`u` on $`\Omega`.
* {forward}`TauCeti.HasWeakLineDerivOn.completeSpace`,
  {forward}`TauCeti.HasWeakLineDerivOn.locallyIntegrableOn`,
  {forward}`TauCeti.HasWeakLineDerivOn.locallyIntegrableOn_deriv` and
  {forward}`TauCeti.HasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul`: the components
  of the definition.
* {forward}`TauCeti.HasWeakFDerivOn.locallyIntegrableOn_deriv`: in finite dimension, a weak Fréchet
  derivative is locally integrable as an operator-valued function.
* {forward}`TauCeti.hasWeakLineDerivOn_iff`: the unbundled restatement of the defining identity.
* {forward}`TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn`: the integrability fact, next
  to Mathlib's {name}`TestFunction.integrable_smul`, that makes the defining integrals honest.
* {forward}`TauCeti.integrable_fderiv_smul_of_locallyIntegrableOn`: the same fact with the
  derivative of the test function written as {name}`fderiv`.
* {forward}`TauCeti.setIntegral_smul_eq_integral_smul` and
  {forward}`TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul`: a test function on
  $`\Omega` and its directional derivative vanish off $`\Omega`, so the defining integrals may
  equivalently be taken over $`\Omega`.
* {forward}`TauCeti.HasWeakLineDerivOn.mono` and {forward}`TauCeti.HasWeakFDerivOn.mono`: a weak
  derivative on $`\Omega` is one on every smaller open set.
* {forward}`TauCeti.exists_forall_hasWeakFDerivOn_eLpNorm_le_of_le`: on an open set of finite
  measure, a common $`L^p` bound for weak derivatives of a family gives a common $`L^q` bound for
  every $`q \le p`.
* {forward}`TauCeti.HasWeakLineDerivOn.congr_ae` and
  {forward}`TauCeti.HasWeakLineDerivOn.congr_ae_deriv`, together with their
  {forward}`TauCeti.HasWeakFDerivOn` counterparts: the notion only sees the function and its weak
  derivative up to almost-everywhere equality on $`\Omega`.
* {forward}`TauCeti.HasWeakLineDerivOn.of_restrict`: a weak derivative for the restriction of $`\mu`
  to a measurable set containing $`\Omega` is one for $`\mu`.
* {forward}`TauCeti.HasWeakLineDerivOn.indicator` and {forward}`TauCeti.HasWeakFDerivOn.indicator`:
  extending a function and its weak derivative by zero off $`\Omega` preserves the weak derivative
  on $`\Omega`.
* {forward}`TauCeti.hasWeakLineDerivOn_zero` and {forward}`TauCeti.hasWeakFDerivOn_zero`: the zero
  function has weak derivative $`0`.
* {forward}`TauCeti.HasWeakLineDerivOn.add`, {forward}`TauCeti.HasWeakLineDerivOn.neg`,
  {forward}`TauCeti.HasWeakLineDerivOn.sub`, {forward}`TauCeti.HasWeakLineDerivOn.const_smul`,
  {forward}`TauCeti.HasWeakLineDerivOn.sum` and their {forward}`TauCeti.HasWeakFDerivOn`
  counterparts: linearity in the function.
* {forward}`TauCeti.HasWeakFDerivOn.prodMk`: the pair of two weakly differentiable maps is weakly
  differentiable, with the paired derivative.
* {forward}`TauCeti.HasWeakLineDerivOn.clm_comp` and {forward}`TauCeti.HasWeakFDerivOn.clm_comp`: a
  continuous linear map on the codomain passes through the weak derivative, which is how a
  vector-valued weak derivative is read off its scalar components.
* {forward}`TauCeti.HasWeakFDerivOn.compLp`: the same for $`L^p` classes, with
  {name}`ContinuousLinearMap.compLp`.
* {forward}`TauCeti.HasWeakLineDerivOn.integral_inner_lineDeriv_eq_neg`: the defining identity
  tested against a test function valued in a finite-dimensional real inner product space,
  $`\int \langle \partial_v \varphi, u \rangle = -\int \langle \varphi, u' \rangle`.
* {forward}`TauCeti.HasWeakLineDerivOn.add_direction`,
  {forward}`TauCeti.HasWeakLineDerivOn.smul_direction`,
  {forward}`TauCeti.HasWeakLineDerivOn.sum_direction` and
  {forward}`TauCeti.hasWeakLineDerivOn_zero_direction`: linearity in the direction, which is what
  makes the {forward}`TauCeti.HasWeakFDerivOn` packaging the right one.
* {forward}`Module.Basis.hasWeakFDerivOn_of_forall`: a candidate weak derivative need only be
  checked in the directions of a basis.
* {forward}`TauCeti.contDiffOn_sum_innerSL_and_hasWeakFDerivOn`: $`C^k` weak derivatives along an
  orthonormal basis assemble into a $`C^k` weak Fréchet derivative.
* {forward}`TauCeti.HasWeakLineDerivOn.hasWeakFDerivOn_toSpanSingleton` and
  {forward}`TauCeti.HasWeakLineDerivOn.hasWeakFDerivOn_toSpanSingletonLIE_compLp`: on $`\mathbb{R}`,
  a weak line derivative in direction $`1` lifts to a weak Fréchet derivative (and via
  {forward (full := TauCeti.HasWeakFDerivOn.compLp)}`compLp` for an $`L^p` derivative).
* {forward}`TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt` and
  {forward}`TauCeti.hasWeakFDerivOn_of_differentiableOn`: for an additive Haar measure $`\mu` on a
  finite-dimensional $`E` with its Borel σ-algebra and a complete $`F`, a function with a classical
  derivative at every point of $`\Omega` whose classical derivative is locally integrable on
  $`\Omega` (for {forward}`TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt`, the function $`u` as well)
  has it as a weak derivative.
* {forward}`ContDiffOn.hasWeakFDerivOn_fderiv`: for an additive Haar measure on a finite-dimensional
  $`E` with its Borel σ-algebra and a complete $`F`, a $`C^1` function on $`\Omega` has its
  classical derivative as weak derivative.
* {forward}`TauCeti.hasWeakFDerivOn_of_forall_integral_fderiv_smul`: for a complete $`F`, any $`\mu`
  and functions $`u` and $`U` that are locally integrable on the whole space, integration by parts
  on the whole space against every smooth function with compact support makes $`U` a weak derivative
  of $`u` on every open set, which is how a function with an integrable singularity, such as a
  fundamental solution, is shown to be weakly differentiable.
* {forward}`TauCeti.hasWeakLineDerivOn_const` and {forward}`TauCeti.hasWeakFDerivOn_const`: against
  an additive Haar measure on a finite-dimensional $`E` with its Borel σ-algebra and for complete
  $`F`, a constant has weak derivative $`0`.
* {forward}`TauCeti.hasWeakFDerivOn_of_eqOn_continuousLinearMap`: under the same assumptions, a map
  that agrees on $`\Omega` with a continuous linear map $`A` has the constant weak derivative $`A`.
* {forward}`TauCeti.HasWeakFDerivOn.locallyIntegrableOn_gradient`: in finite dimension, a weak
  gradient is locally integrable on $`\Omega`.
* {forward}`TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn`: for an additive Haar measure on a
  finite-dimensional inner product space $`E` with its Borel σ-algebra, a $`C^1` function on
  $`\Omega` has weak derivative the linear functional represented by its gradient.
* {forward}`TauCeti.hasWeakFDerivOn_testFunction`: under the same assumptions, a test function has
  weak derivative the linear functional represented by its gradient.
* {forward}`TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient`: the gradient of a
  test function vanishes off its support, so pairings with it may be integrated over any set
  containing it.
* {forward}`TauCeti.HasWeakLineDerivOn.ae_eq` and {forward}`TauCeti.HasWeakFDerivOn.ae_eq`: for a
  finite-dimensional $`E` with its Borel σ-algebra, uniqueness almost everywhere on $`\Omega`.
* {forward}`TauCeti.HasWeakLineDerivOn.ae_eq_zero_of_isOpen`: under the same assumptions, a weak
  line derivative vanishes almost everywhere on an open set where the function does.
* {forward}`TauCeti.HasWeakFDerivOn.ae_apply_eq_zero_of_notMem_tsupport`: in particular, a weak
  derivative vanishes almost everywhere on $`\Omega` off the support of the function, in each
  direction and, as {forward}`TauCeti.HasWeakFDerivOn.ae_eq_zero_of_notMem_tsupport`, as a linear
  map.
* {forward}`TauCeti.HasWeakLineDerivOn.ae_eq_lineDeriv` and
  {forward}`TauCeti.HasWeakFDerivOn.ae_eq_fderiv`: for an additive Haar measure on a
  finite-dimensional $`E` with its Borel σ-algebra, where the classical derivative exists and is
  locally integrable on $`\Omega`, the weak one agrees with it almost everywhere.
-/

public section

namespace TauCeti

open _root_.MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {v : E}

/-! ### The definitions -/

section Defs

variable [MeasurableSpace E] {μ : Measure E} {u u' : E → F}

/-- {lean}`HasWeakLineDerivOn μ Ω u u' v` says that {lean}`u'` is a *weak derivative* of {lean}`u`
in the direction {lean}`v` on the open set {lean}`Ω`, relative to the measure {lean}`μ`: the
codomain {lean}`F` is complete, both functions are locally integrable on {lean}`Ω`, and the
integration-by-parts identity

$`\int (\partial_v \varphi) \cdot u \, d\mu = - \int \varphi \cdot u' \, d\mu`

holds for every test function $`\varphi : \mathcal{D}(\Omega, \mathbb{R})`, that is, for every
smooth $`\varphi : E \to \mathbb{R}` whose support is compact and contained in {lean}`Ω`.

Local integrability and completeness of {lean}`F` are part of the definition because without them
the identity is a statement about junk-valued integrals — {name}`MeasureTheory.integral` is $`0` on
a non-integrable function, and $`0` outright on an incomplete codomain — and would be satisfied by
pairs that are not weakly differentiable at all; see the module docstring. They are recovered by
{forward}`TauCeti.HasWeakLineDerivOn.locallyIntegrableOn`,
{forward}`TauCeti.HasWeakLineDerivOn.locallyIntegrableOn_deriv` and
{forward}`TauCeti.HasWeakLineDerivOn.completeSpace`, the last of which is how a proof gets the
{lean}`CompleteSpace F` instance.

For the intended {lean}`μ`, an additive Haar measure on a finite-dimensional {lean}`E` with its
Borel σ-algebra, this says exactly that {lean}`u'` represents the distributional derivative
$`\partial_v u` on {lean}`Ω`, and {lean}`[μ.IsAddHaarMeasure]` on such an {lean}`E` is the
hypothesis of every result identifying the two
({forward}`TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt` and
{forward}`TauCeti.hasWeakLineDerivOn_const` among them). For a {lean}`μ` that is not translation
invariant the identity is instead the adjoint of $`\partial_v` relative to {lean}`μ` — with a weight
$`w` it describes $`\partial_v (w \cdot u)`, so a constant need not have weak derivative $`0`; see
the module docstring.
-/
def HasWeakLineDerivOn (μ : Measure E) (Ω : Opens E) (u u' : E → F) (v : E) : Prop :=
  CompleteSpace F ∧ LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn u' Ω μ ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u x ∂μ = -∫ x, (φ : E → ℝ) x • u' x ∂μ

/-- The constructor-and-eliminator form of {name}`HasWeakLineDerivOn`, using bundled test functions.
The definition is sealed by the module system, so downstream modules use this theorem rather than
unfolding it. -/
theorem hasWeakLineDerivOn_iff_testFunction :
    HasWeakLineDerivOn μ Ω u u' v ↔
      CompleteSpace F ∧ LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn u' Ω μ ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u x ∂μ =
            -∫ x, (φ : E → ℝ) x • u' x ∂μ :=
  Iff.rfl

/-- The codomain of a weak derivative is complete; use as {tactic}`have := h.completeSpace`. -/
theorem HasWeakLineDerivOn.completeSpace (h : HasWeakLineDerivOn μ Ω u u' v) :
    CompleteSpace F := h.1

/-- A function that has a weak derivative on {lean}`Ω` is locally integrable on {lean}`Ω`. -/
theorem HasWeakLineDerivOn.locallyIntegrableOn (h : HasWeakLineDerivOn μ Ω u u' v) :
    LocallyIntegrableOn u Ω μ := h.2.1

/-- A weak derivative on {lean}`Ω` is locally integrable on {lean}`Ω`. -/
theorem HasWeakLineDerivOn.locallyIntegrableOn_deriv (h : HasWeakLineDerivOn μ Ω u u' v) :
    LocallyIntegrableOn u' Ω μ := h.2.2.1

/-- The integration-by-parts identity defining a weak derivative. -/
theorem HasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul
    (h : HasWeakLineDerivOn μ Ω u u' v) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u x ∂μ = -∫ x, (φ : E → ℝ) x • u' x ∂μ := h.2.2.2 φ

/-- {lean}`HasWeakFDerivOn μ Ω u U` says that {lean}`U : E → E →L[ℝ] F` is a *weak (Fréchet)
derivative* of {lean}`u` on the open set {lean}`Ω`: for every direction $`v`, the function
$`x \mapsto U x v` is a weak derivative of {lean}`u` in the direction $`v`. In particular {lean}`F`
is complete and {lean}`u` and each $`x \mapsto U x v` are locally integrable on {lean}`Ω`.

Requiring {lean}`u` and {lean}`U` to be $`L^p` on {lean}`Ω` is what cuts out the first-order Sobolev
space $`W^{1,p}(\Omega)`. -/
def HasWeakFDerivOn (μ : Measure E) (Ω : Opens E) (u : E → F) (U : E → E →L[ℝ] F) : Prop :=
  ∀ v : E, HasWeakLineDerivOn μ Ω u (fun x => U x v) v

/-- A weak Fréchet derivative is equivalently a weak directional derivative in every direction. This
is the constructor-and-eliminator form of {name}`HasWeakFDerivOn`; its sealed definition cannot be
unfolded from a downstream module. -/
theorem hasWeakFDerivOn_iff {U : E → E →L[ℝ] F} :
    HasWeakFDerivOn μ Ω u U ↔
      ∀ v : E, HasWeakLineDerivOn μ Ω u (fun x => U x v) v :=
  Iff.rfl

/-- The codomain of a weak Fréchet derivative is complete; use as {tactic}`have := h.completeSpace`.
-/
theorem HasWeakFDerivOn.completeSpace {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) :
    CompleteSpace F := (h 0).completeSpace

/-- A function that has a weak Fréchet derivative on {lean}`Ω` is locally integrable on {lean}`Ω`.
-/
theorem HasWeakFDerivOn.locallyIntegrableOn {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) :
    LocallyIntegrableOn u Ω μ := (h 0).locallyIntegrableOn

/-- The defining identity of a weak derivative, stated for unbundled test functions: for a complete
{lean}`F` and locally integrable {lean}`u` and {lean}`u'`, weak differentiability is exactly the
integration-by-parts identity against every smooth compactly supported function with support
inside {lean}`Ω`. -/
theorem hasWeakLineDerivOn_iff [CompleteSpace F] (hu : LocallyIntegrableOn u Ω μ)
    (hu' : LocallyIntegrableOn u' Ω μ) :
    HasWeakLineDerivOn μ Ω u u' v ↔
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x, lineDeriv ℝ φ x v • u x ∂μ = -∫ x, φ x • u' x ∂μ :=
  ⟨fun h φ hφ hφc hφs => h.integral_lineDeriv_smul_eq_neg_integral_smul ⟨φ, hφ, hφc, hφs⟩,
    fun h =>
      ⟨‹CompleteSpace F›, hu, hu', fun φ => h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset⟩⟩

/-- A weak derivative on {lean}`Ω` is a weak derivative on every smaller open set: weak
differentiability is a local notion. -/
theorem HasWeakLineDerivOn.mono {Ω' : Opens E} (h : HasWeakLineDerivOn μ Ω u u' v) (hΩ : Ω' ≤ Ω) :
    HasWeakLineDerivOn μ Ω' u u' v :=
  ⟨h.completeSpace, h.locallyIntegrableOn.mono_set hΩ, h.locallyIntegrableOn_deriv.mono_set hΩ,
    fun φ => h.integral_lineDeriv_smul_eq_neg_integral_smul
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩⟩

/-- A weak Fréchet derivative on {lean}`Ω` is one on every smaller open set. -/
theorem HasWeakFDerivOn.mono {U : E → E →L[ℝ] F} {Ω' : Opens E} (h : HasWeakFDerivOn μ Ω u U)
    (hΩ : Ω' ≤ Ω) : HasWeakFDerivOn μ Ω' u U := fun v => (h v).mono hΩ

open scoped ENNReal NNReal in
/-- On an open set {lean}`Ω` of finite measure, a bound in $`L^p(\Omega)` for weak derivatives of a
family of functions gives one in $`L^q(\Omega)` for every $`q \le p`. -/
theorem exists_forall_hasWeakFDerivOn_eLpNorm_le_of_le {p q : ℝ≥0∞} (hqp : q ≤ p)
    (hΩ : μ Ω ≠ (∞ : ℝ≥0∞)) {ι : Type*} {w : ι → E → F} {c : ℝ≥0}
    (hc : ∀ i, ∃ U, HasWeakFDerivOn μ Ω (w i) U ∧ eLpNorm U p (μ.restrict Ω) ≤ c) :
    ∃ c' : ℝ≥0, ∀ i, ∃ U, HasWeakFDerivOn μ Ω (w i) U ∧ eLpNorm U q (μ.restrict Ω) ≤ c' := by
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  obtain ⟨c', hc'⟩ := exists_eLpNorm_le_mul_eLpNorm_of_le (μ := μ.restrict Ω) (E := E →L[ℝ] F) hqp
  refine ⟨c' * c, fun i => ?_⟩
  obtain ⟨U, hU, hUc⟩ := hc i
  exact ⟨U, hU, (hc' U).trans (by push_cast; gcongr)⟩

/-- Every direction of a weak Fréchet derivative is a weak directional derivative. -/
theorem HasWeakFDerivOn.hasWeakLineDerivOn {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U)
    (v : E) : HasWeakLineDerivOn μ Ω u (fun x => U x v) v := h v

/-- In finite dimension, a weak derivative {lean}`U` of {lean}`u` on {lean}`Ω` is locally integrable
on {lean}`Ω` as an operator-valued function: it is a finite sum of its values on a basis, each
locally integrable by definition. -/
theorem HasWeakFDerivOn.locallyIntegrableOn_deriv [FiniteDimensional ℝ E] {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u U) : LocallyIntegrableOn U Ω μ := by
  let b := Module.finBasis ℝ E
  -- The `i`-th term `x ↦ (b.coord i).smulRight (U x (b i))` of the expansion of `U` in `b`.
  let g : Fin (Module.finrank ℝ E) → E → E →L[ℝ] F := fun i x =>
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F (LinearMap.toContinuousLinearMap (b.coord i))
      (U x (b i))
  have hU : U = fun x => ∑ i, g i x := by
    funext x
    ext v
    calc U x v = U x (∑ i, b.repr v i • b i) := by rw [b.sum_repr]
      _ = _ := by rw [map_sum]; simp [g]
  have hg : ∀ i, LocallyIntegrableOn (g i) Ω μ := fun i =>
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F _).locallyIntegrableOn_comp
      (h.hasWeakLineDerivOn (b i)).locallyIntegrableOn_deriv
  have hsum : LocallyIntegrableOn (fun x => ∑ i, g i x) Ω μ :=
    locallyIntegrableOn_finsetSum Finset.univ fun i _ => hg i
  rwa [hU]

/-- Integration by parts on the whole space against every smooth function with compact support makes
{lean}`U` a weak derivative of {lean}`u` on every open set, provided {lean}`F` is complete and
{lean}`u` and {lean}`U` are locally integrable on the whole space. This is how a function with an
integrable singularity, such as a fundamental solution, is shown to be weakly differentiable. -/
theorem hasWeakFDerivOn_of_forall_integral_fderiv_smul [CompleteSpace F] {U : E → E →L[ℝ] F}
    (hu : LocallyIntegrable u μ) (hU : LocallyIntegrable U μ)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ v,
      ∫ x, fderiv ℝ g x v • u x ∂μ = -∫ x, g x • U x v ∂μ) (Ω : Opens E) :
    HasWeakFDerivOn μ Ω u U := by
  refine fun v ↦ ⟨inferInstance, hu.locallyIntegrableOn _, ?_, fun φ ↦ ?_⟩
  · simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp
      (hU.locallyIntegrableOn Ω)
  have hφ : ContDiff ℝ ∞ (φ : E → ℝ) := φ.contDiff
  simp_rw [((hφ.differentiable (by simp)) _).lineDeriv_eq_fderiv]
  exact h φ hφ φ.hasCompactSupport v

/-- The zero function has weak derivative $`0` in every direction, for every {lean}`μ`: no
translation invariance is needed, since both sides of the defining identity vanish. Completeness of
{lean}`F` is assumed because it is part of {name}`TauCeti.HasWeakLineDerivOn`. This is the zero of
the vector space structure that {forward}`TauCeti.HasWeakLineDerivOn.add`,
{forward}`TauCeti.HasWeakLineDerivOn.neg` and {forward}`TauCeti.HasWeakLineDerivOn.const_smul`
supply. -/
@[simp]
theorem hasWeakLineDerivOn_zero [CompleteSpace F] :
    HasWeakLineDerivOn μ Ω (0 : E → F) (0 : E → F) v :=
  ⟨‹CompleteSpace F›, locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ => by simp⟩

/-- The zero function has weak Fréchet derivative $`0`, for every {lean}`μ`. -/
@[simp]
theorem hasWeakFDerivOn_zero [CompleteSpace F] : HasWeakFDerivOn μ Ω (0 : E → F) 0 :=
  fun _ => hasWeakLineDerivOn_zero

/-- Weak differentiation commutes with negation. -/
theorem HasWeakLineDerivOn.neg (h : HasWeakLineDerivOn μ Ω u u' v) :
    HasWeakLineDerivOn μ Ω (-u) (-u') v := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn.neg, h.locallyIntegrableOn_deriv.neg, fun φ => ?_⟩
  simp only [Pi.neg_apply, smul_neg, integral_neg,
    h.integral_lineDeriv_smul_eq_neg_integral_smul φ, neg_neg]

/-- Weak Fréchet differentiation commutes with negation. -/
theorem HasWeakFDerivOn.neg {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) :
    HasWeakFDerivOn μ Ω (-u) (-U) := fun v => (h v).neg

/-- Weak differentiation commutes with multiplication by a scalar. -/
theorem HasWeakLineDerivOn.const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (h : HasWeakLineDerivOn μ Ω u u' v) (c : 𝕜) :
    HasWeakLineDerivOn μ Ω (c • u) (c • u') v := by
  refine ⟨h.completeSpace, fun x hx => (h.locallyIntegrableOn x hx).smul c,
    fun x hx => (h.locallyIntegrableOn_deriv x hx).smul c, fun φ => ?_⟩
  simp only [Pi.smul_apply, smul_comm _ c, integral_smul,
    h.integral_lineDeriv_smul_eq_neg_integral_smul φ, smul_neg]

/-- Weak Fréchet differentiation commutes with multiplication by a scalar. -/
theorem HasWeakFDerivOn.const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u U) (c : 𝕜) :
    HasWeakFDerivOn μ Ω (c • u) (c • U) := fun v => (h v).const_smul c

end Defs

/-! ### Integrability of the defining integrands -/

section Integrability

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {u u' : E → F}

/-- The direction-{lean}`v` derivative of a test function on {lean}`Ω` is again a test function on
{lean}`Ω`, so it too scales a function locally integrable on {lean}`Ω` to a globally integrable one.
-/
theorem integrable_lineDeriv_smul_of_locallyIntegrableOn {w : E → F}
    (hw : LocallyIntegrableOn w Ω μ) (φ : 𝓓(Ω, ℝ)) (v : E) :
    Integrable (fun x => lineDeriv ℝ (φ : E → ℝ) x v • w x) μ := by
  simpa only [TestFunction.lineDerivCLM_apply_of_le le_top] using
    (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)).integrable_smul hw

/-- The {name}`fderiv` form of {name}`TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn`: a
first derivative of a test function on {lean}`Ω` scales a function locally integrable on {lean}`Ω`
to a globally integrable one. -/
theorem integrable_fderiv_smul_of_locallyIntegrableOn {w : E → F}
    (hw : LocallyIntegrableOn w Ω μ) (φ : 𝓓(Ω, ℝ)) (v : E) :
    Integrable (fun x => fderiv ℝ (φ : E → ℝ) x v • w x) μ := by
  have hφ (x : E) : lineDeriv ℝ (φ : E → ℝ) x v = fderiv ℝ (φ : E → ℝ) x v :=
    (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  simpa only [hφ] using integrable_lineDeriv_smul_of_locallyIntegrableOn hw φ v

omit [OpensMeasurableSpace E] in
/-- A test function on {lean}`Ω` vanishes off {lean}`Ω`, so integrating $`\varphi \cdot w` over
{lean}`Ω` is the same as integrating it over the whole space. -/
theorem setIntegral_smul_eq_integral_smul {w : E → F} (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set E), (φ : E → ℝ) x • w x ∂μ = ∫ x, (φ : E → ℝ) x • w x ∂μ := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport fun hmem => hx (φ.tsupport_subset hmem)]
  simp

omit [OpensMeasurableSpace E] in
/-- The direction-{lean}`v` derivative of a test function on {lean}`Ω` vanishes off {lean}`Ω` too,
so the same truncation holds for $`(\partial_v \varphi) \cdot w`. -/
theorem setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul {w : E → F} (φ : 𝓓(Ω, ℝ)) (v : E) :
    ∫ x in (Ω : Set E), lineDeriv ℝ (φ : E → ℝ) x v • w x ∂μ =
      ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • w x ∂μ := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [lineDeriv_of_notMem_tsupport (fun hmem => hx (φ.tsupport_subset hmem)) v]
  simp

omit [OpensMeasurableSpace E] in
/-- Replacing {lean}`u` by a function agreeing with it almost everywhere on {lean}`Ω` preserves the
weak derivative: only the restriction of {lean}`u` to {lean}`Ω` is seen. -/
theorem HasWeakLineDerivOn.congr_ae {w : E → F} (h : HasWeakLineDerivOn μ Ω u u' v)
    (hw : u =ᵐ[μ.restrict Ω] w) : HasWeakLineDerivOn μ Ω w u' v := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn.congr hw, h.locallyIntegrableOn_deriv,
    fun φ => ?_⟩
  rw [← h.integral_lineDeriv_smul_eq_neg_integral_smul φ]
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hw] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · rw [lineDeriv_of_notMem_tsupport (fun h' => hxΩ (φ.tsupport_subset h')) v]
    simp

omit [OpensMeasurableSpace E] in
/-- Replacing {lean}`u'` by a function agreeing with it almost everywhere on {lean}`Ω` preserves the
weak derivative. -/
theorem HasWeakLineDerivOn.congr_ae_deriv {w : E → F} (h : HasWeakLineDerivOn μ Ω u u' v)
    (hw : u' =ᵐ[μ.restrict Ω] w) : HasWeakLineDerivOn μ Ω u w v := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn, h.locallyIntegrableOn_deriv.congr hw,
    fun φ => ?_⟩
  rw [h.integral_lineDeriv_smul_eq_neg_integral_smul φ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hw] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · rw [image_eq_zero_of_notMem_tsupport (fun h' => hxΩ (φ.tsupport_subset h'))]
    simp

omit [OpensMeasurableSpace E] in
/-- A weak derivative on {lean}`Ω` for the restriction of {lean}`μ` to a measurable set
$`s \supseteq \Omega` is a weak derivative for {lean}`μ`: the test functions are supported in
{lean}`Ω`, where the two measures agree. -/
theorem HasWeakLineDerivOn.of_restrict {s : Set E} (hs : MeasurableSet s)
    (hΩ : (Ω : Set E) ⊆ s) (h : HasWeakLineDerivOn (μ.restrict s) Ω u u' v) :
    HasWeakLineDerivOn μ Ω u u' v := by
  have hloc {w : E → F} (hw : LocallyIntegrableOn w Ω (μ.restrict s)) :
      LocallyIntegrableOn w Ω μ := fun x hx ↦ by
    obtain ⟨t, ht, hint⟩ := hw x hx
    refine ⟨t ∩ Ω, Filter.inter_mem ht self_mem_nhdsWithin, ?_⟩
    rw [IntegrableOn, Measure.restrict_restrict' hs] at hint
    exact hint.mono_measure (Measure.restrict_mono (Set.inter_subset_inter_right t hΩ) le_rfl)
  refine ⟨h.completeSpace, hloc h.locallyIntegrableOn, hloc h.locallyIntegrableOn_deriv,
    fun φ => ?_⟩
  have hsub {w : E → F} (hw : ∀ x ∉ (Ω : Set E), w x = 0) : ∫ x, w x ∂μ.restrict s = ∫ x, w x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hw x fun h' => hx (hΩ h')
  rw [← hsub fun x hx => by
      rw [lineDeriv_of_notMem_tsupport (fun h' => hx (φ.tsupport_subset h')) v, zero_smul],
    ← hsub fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (φ.tsupport_subset h')), zero_smul]]
  exact h.integral_lineDeriv_smul_eq_neg_integral_smul φ

omit [OpensMeasurableSpace E] in
/-- Replacing {lean}`u` by a function agreeing with it almost everywhere on {lean}`Ω` preserves the
weak Fréchet derivative. -/
theorem HasWeakFDerivOn.congr_ae {U : E → E →L[ℝ] F} {w : E → F} (h : HasWeakFDerivOn μ Ω u U)
    (hw : u =ᵐ[μ.restrict Ω] w) : HasWeakFDerivOn μ Ω w U := fun v => (h v).congr_ae hw

omit [OpensMeasurableSpace E] in
/-- Replacing {lean}`U` by a map agreeing with it almost everywhere on {lean}`Ω` preserves the weak
Fréchet derivative. -/
theorem HasWeakFDerivOn.congr_ae_deriv {U W : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U)
    (hW : U =ᵐ[μ.restrict Ω] W) : HasWeakFDerivOn μ Ω u W := fun v =>
  (h v).congr_ae_deriv (hW.mono fun _ hx => congrArg (· v) hx)

/-- Extending a function and its weak directional derivative by zero preserves the weak
derivative on the original domain {lean}`Ω`. -/
theorem HasWeakLineDerivOn.indicator (h : HasWeakLineDerivOn μ Ω u u' v) :
    HasWeakLineDerivOn μ Ω ((Ω : Set E).indicator u) ((Ω : Set E).indicator u') v :=
  have hΩ : NullMeasurableSet (Ω : Set E) μ := Ω.isOpen.measurableSet.nullMeasurableSet
  (h.congr_ae (indicator_ae_eq_restrict hΩ).symm).congr_ae_deriv
    (indicator_ae_eq_restrict hΩ).symm

/-- Extending a function and its weak Fréchet derivative field by zero preserves the weak
derivative on the original domain {lean}`Ω`. -/
theorem HasWeakFDerivOn.indicator {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) :
    HasWeakFDerivOn μ Ω ((Ω : Set E).indicator u) ((Ω : Set E).indicator U) :=
  have hΩ : NullMeasurableSet (Ω : Set E) μ := Ω.isOpen.measurableSet.nullMeasurableSet
  (h.congr_ae (indicator_ae_eq_restrict hΩ).symm).congr_ae_deriv
    (indicator_ae_eq_restrict hΩ).symm

end Integrability

/-! ### Linearity -/

section Linearity

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}

/-- Weak differentiation is additive. -/
theorem HasWeakLineDerivOn.add {u₁ u₁' u₂ u₂' : E → F} (h₁ : HasWeakLineDerivOn μ Ω u₁ u₁' v)
    (h₂ : HasWeakLineDerivOn μ Ω u₂ u₂' v) :
    HasWeakLineDerivOn μ Ω (u₁ + u₂) (u₁' + u₂') v := by
  refine ⟨h₁.completeSpace, h₁.locallyIntegrableOn.add h₂.locallyIntegrableOn,
    h₁.locallyIntegrableOn_deriv.add h₂.locallyIntegrableOn_deriv, fun φ => ?_⟩
  have hleft : ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • (u₁ + u₂) x ∂μ =
      (∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u₁ x ∂μ) +
        ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u₂ x ∂μ := by
    simp only [Pi.add_apply, smul_add]
    exact integral_add
      (integrable_lineDeriv_smul_of_locallyIntegrableOn h₁.locallyIntegrableOn φ v)
      (integrable_lineDeriv_smul_of_locallyIntegrableOn h₂.locallyIntegrableOn φ v)
  have hright : ∫ x, (φ : E → ℝ) x • (u₁' + u₂') x ∂μ =
      (∫ x, (φ : E → ℝ) x • u₁' x ∂μ) + ∫ x, (φ : E → ℝ) x • u₂' x ∂μ := by
    simp only [Pi.add_apply, smul_add]
    exact integral_add (φ.integrable_smul h₁.locallyIntegrableOn_deriv)
      (φ.integrable_smul h₂.locallyIntegrableOn_deriv)
  rw [hleft, hright, h₁.integral_lineDeriv_smul_eq_neg_integral_smul φ,
    h₂.integral_lineDeriv_smul_eq_neg_integral_smul φ, neg_add]

/-- Weak differentiation is compatible with subtraction. -/
theorem HasWeakLineDerivOn.sub {u₁ u₁' u₂ u₂' : E → F} (h₁ : HasWeakLineDerivOn μ Ω u₁ u₁' v)
    (h₂ : HasWeakLineDerivOn μ Ω u₂ u₂' v) :
    HasWeakLineDerivOn μ Ω (u₁ - u₂) (u₁' - u₂') v := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Weak differentiation commutes with a finite sum of functions. -/
theorem HasWeakLineDerivOn.sum {ι : Type*} [CompleteSpace F] {w w' : ι → E → F} (s : Finset ι)
    (h : ∀ i ∈ s, HasWeakLineDerivOn μ Ω (w i) (w' i) v) :
    HasWeakLineDerivOn μ Ω (fun x => ∑ i ∈ s, w i x) (fun x => ∑ i ∈ s, w' i x) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact hasWeakLineDerivOn_zero
  | insert a s ha ih =>
      have key := (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      have e : ∀ z : ι → E → F,
          (fun x => ∑ i ∈ insert a s, z i x) = z a + fun x => ∑ i ∈ s, z i x :=
        fun z => funext fun x => by simp [Finset.sum_insert ha]
      rw [e w, e w']
      exact key

/-- Weak differentiation commutes with a continuous linear map on the codomain. -/
theorem HasWeakLineDerivOn.clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (h : HasWeakLineDerivOn μ Ω u u' v) (L : F →L[ℝ] G) :
    HasWeakLineDerivOn μ Ω (fun x => L (u x)) (fun x => L (u' x)) v := by
  have := h.completeSpace
  refine ⟨‹CompleteSpace G›, L.locallyIntegrableOn_comp h.locallyIntegrableOn,
    L.locallyIntegrableOn_comp h.locallyIntegrableOn_deriv, fun φ => ?_⟩
  calc ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • L (u x) ∂μ
      = L (∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u x ∂μ) := by
        rw [← ContinuousLinearMap.integral_comp_comm L
          (integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn φ v)]
        simp
    _ = L (-∫ x, (φ : E → ℝ) x • u' x ∂μ) := by
        rw [h.integral_lineDeriv_smul_eq_neg_integral_smul φ]
    _ = -∫ x, (φ : E → ℝ) x • L (u' x) ∂μ := by
        rw [map_neg]
        congr 1
        rw [← ContinuousLinearMap.integral_comp_comm L
          (φ.integrable_smul h.locallyIntegrableOn_deriv)]
        simp

/-- Weak Fréchet differentiation is additive. -/
theorem HasWeakFDerivOn.add {u₁ u₂ : E → F} {U₁ U₂ : E → E →L[ℝ] F}
    (h₁ : HasWeakFDerivOn μ Ω u₁ U₁) (h₂ : HasWeakFDerivOn μ Ω u₂ U₂) :
    HasWeakFDerivOn μ Ω (u₁ + u₂) (U₁ + U₂) := fun v => (h₁ v).add (h₂ v)

/-- Weak Fréchet differentiation is compatible with subtraction. -/
theorem HasWeakFDerivOn.sub {u₁ u₂ : E → F} {U₁ U₂ : E → E →L[ℝ] F}
    (h₁ : HasWeakFDerivOn μ Ω u₁ U₁) (h₂ : HasWeakFDerivOn μ Ω u₂ U₂) :
    HasWeakFDerivOn μ Ω (u₁ - u₂) (U₁ - U₂) := fun v => (h₁ v).sub (h₂ v)

/-- Weak Fréchet differentiation commutes with a finite sum of functions. -/
theorem HasWeakFDerivOn.sum {ι : Type*} [CompleteSpace F] {w : ι → E → F}
    {W : ι → E → E →L[ℝ] F} (s : Finset ι) (h : ∀ i ∈ s, HasWeakFDerivOn μ Ω (w i) (W i)) :
    HasWeakFDerivOn μ Ω (fun x => ∑ i ∈ s, w i x) (fun x => ∑ i ∈ s, W i x) := fun v => by
  simpa using HasWeakLineDerivOn.sum s fun i hi => h i hi v

/-- Weak Fréchet differentiation commutes with a continuous linear map on the codomain. -/
theorem HasWeakFDerivOn.clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) (L : F →L[ℝ] G) :
    HasWeakFDerivOn μ Ω (fun x => L (u x)) (fun x => L.comp (U x)) := fun v =>
  (h v).clm_comp L

/-- *Weak derivatives commute with continuous linear maps, for $`L^p` classes.* If {lean}`D` is a
weak derivative of {lean}`f` on {lean}`Ω`, then $`M \circ D` is a weak derivative of $`M \circ f`.
-/
theorem HasWeakFDerivOn.compLp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {p : ENNReal} {f : Lp F p (μ.restrict Ω)}
    {D : Lp (E →L[ℝ] F) p (μ.restrict Ω)} (h : HasWeakFDerivOn μ Ω f D) (M : F →L[ℝ] G) :
    HasWeakFDerivOn μ Ω (M.compLp f) ((ContinuousLinearMap.compL ℝ E F G M).compLp D) :=
  ((h.clm_comp M).congr_ae (M.coeFn_compLp' f).symm).congr_ae_deriv
    ((ContinuousLinearMap.compL ℝ E F G M).coeFn_compLp' D).symm

/-- *Weak derivatives of pairs.* The pair of two weakly differentiable maps is weakly
differentiable, with the paired derivative. -/
theorem HasWeakFDerivOn.prodMk {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {Df : E → E →L[ℝ] F} {Dg : E → E →L[ℝ] G}
    (hf : HasWeakFDerivOn μ Ω f Df) (hg : HasWeakFDerivOn μ Ω g Dg) :
    HasWeakFDerivOn μ Ω (fun x => (f x, g x)) fun x => (Df x).prod (Dg x) := by
  have : CompleteSpace F := hf.completeSpace
  have : CompleteSpace G := hg.completeSpace
  have h := (hf.clm_comp (ContinuousLinearMap.inl ℝ F G)).add
    (hg.clm_comp (ContinuousLinearMap.inr ℝ F G))
  convert h using 1
  · ext x <;> simp
  · ext x v <;> simp

omit [OpensMeasurableSpace E] in
/-- In the direction $`0` every locally integrable function has weak derivative $`0`. -/
theorem hasWeakLineDerivOn_zero_direction [CompleteSpace F] {u : E → F}
    (hu : LocallyIntegrableOn u Ω μ) : HasWeakLineDerivOn μ Ω u (0 : E → F) 0 :=
  ⟨‹CompleteSpace F›, hu, locallyIntegrableOn_zero, fun φ => by simp [lineDeriv_zero]⟩

/-- The weak derivative is additive in the direction of differentiation. Together with
{forward}`TauCeti.HasWeakLineDerivOn.smul_direction` this is what makes packaging the directional
weak derivatives into a single continuous linear map, as {name}`TauCeti.HasWeakFDerivOn` does, the
right move. -/
theorem HasWeakLineDerivOn.add_direction {u u₁' u₂' : E → F} {v₁ v₂ : E}
    (h₁ : HasWeakLineDerivOn μ Ω u u₁' v₁) (h₂ : HasWeakLineDerivOn μ Ω u u₂' v₂) :
    HasWeakLineDerivOn μ Ω u (u₁' + u₂') (v₁ + v₂) := by
  refine ⟨h₁.completeSpace, h₁.locallyIntegrableOn,
    h₁.locallyIntegrableOn_deriv.add h₂.locallyIntegrableOn_deriv, fun φ => ?_⟩
  have hsplit : ∀ x, lineDeriv ℝ (φ : E → ℝ) x (v₁ + v₂) =
      lineDeriv ℝ (φ : E → ℝ) x v₁ + lineDeriv ℝ (φ : E → ℝ) x v₂ := fun x => by
    simp only [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, map_add]
  have hleft : ∫ x, lineDeriv ℝ (φ : E → ℝ) x (v₁ + v₂) • u x ∂μ =
      (∫ x, lineDeriv ℝ (φ : E → ℝ) x v₁ • u x ∂μ) +
        ∫ x, lineDeriv ℝ (φ : E → ℝ) x v₂ • u x ∂μ := by
    simp only [hsplit, add_smul]
    exact integral_add
      (integrable_lineDeriv_smul_of_locallyIntegrableOn h₁.locallyIntegrableOn φ v₁)
      (integrable_lineDeriv_smul_of_locallyIntegrableOn h₁.locallyIntegrableOn φ v₂)
  have hright : ∫ x, (φ : E → ℝ) x • (u₁' + u₂') x ∂μ =
      (∫ x, (φ : E → ℝ) x • u₁' x ∂μ) + ∫ x, (φ : E → ℝ) x • u₂' x ∂μ := by
    simp only [Pi.add_apply, smul_add]
    exact integral_add (φ.integrable_smul h₁.locallyIntegrableOn_deriv)
      (φ.integrable_smul h₂.locallyIntegrableOn_deriv)
  rw [hleft, hright, h₁.integral_lineDeriv_smul_eq_neg_integral_smul φ,
    h₂.integral_lineDeriv_smul_eq_neg_integral_smul φ, neg_add]

/-- The weak derivative is additive over a finite sum of directions. -/
theorem HasWeakLineDerivOn.sum_direction {ι : Type*} [CompleteSpace F] {u : E → F}
    {u' : ι → E → F} {w : ι → E} (s : Finset ι) (hu : LocallyIntegrableOn u Ω μ)
    (h : ∀ i ∈ s, HasWeakLineDerivOn μ Ω u (u' i) (w i)) :
    HasWeakLineDerivOn μ Ω u (fun x => ∑ i ∈ s, u' i x) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact hasWeakLineDerivOn_zero_direction hu
  | insert a s ha ih =>
      have key := (h a (Finset.mem_insert_self a s)).add_direction
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      have e : (fun x => ∑ i ∈ insert a s, u' i x) = u' a + fun x => ∑ i ∈ s, u' i x :=
        funext fun x => by simp [Finset.sum_insert ha]
      rw [e, Finset.sum_insert ha]
      exact key

end Linearity

/-! ### Testing against vector-valued test functions -/

section Inner

open scoped InnerProductSpace

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The weak derivative identity tested against a vector-valued test function through the inner
product: if {lean}`u'` is a weak derivative of {lean}`u` in the direction {lean}`v` on {lean}`Ω`,
then $`\int \langle \partial_v \varphi, u \rangle = -\int \langle \varphi, u' \rangle` for every
$`\varphi \in \mathcal{D}(\Omega, V)`. The proof tests against the coordinates of {lean}`φ` in an
orthonormal basis. -/
theorem HasWeakLineDerivOn.integral_inner_lineDeriv_eq_neg {u u' : E → V}
    (h : HasWeakLineDerivOn μ Ω u u' v) (φ : 𝓓(Ω, V)) :
    ∫ x, ⟪lineDeriv ℝ (φ : E → V) x v, u x⟫_ℝ ∂μ = -∫ x, ⟪(φ : E → V) x, u' x⟫_ℝ ∂μ := by
  let b := stdOrthonormalBasis ℝ V
  let ψ : Fin (Module.finrank ℝ V) → 𝓓(Ω, ℝ) := fun i =>
    TestFunction.postcompCLM (innerSL ℝ (b i)) φ
  have hψ (i) : (ψ i : E → ℝ) = innerSL ℝ (b i) ∘ (φ : E → V) :=
    TestFunction.postcompCLM_apply _ φ
  have hφd : Differentiable ℝ (φ : E → V) := φ.contDiff.differentiable (by simp)
  have hψd (i) (x : E) :
      lineDeriv ℝ (ψ i : E → ℝ) x v = ⟪b i, lineDeriv ℝ (φ : E → V) x v⟫_ℝ := by
    have h₁ : HasFDerivAt (innerSL ℝ (b i) ∘ (φ : E → V))
        ((innerSL ℝ (b i)).comp (fderiv ℝ (φ : E → V) x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x (hφd x).hasFDerivAt
    rw [hψ, h₁.hasLineDerivAt v |>.lineDeriv, (hφd x).lineDeriv_eq_fderiv]
    simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hw (i) := h.clm_comp (innerSL ℝ (b i))
  calc ∫ x, ⟪lineDeriv ℝ (φ : E → V) x v, u x⟫_ℝ ∂μ
      = ∫ x, ∑ i, lineDeriv ℝ (ψ i : E → ℝ) x v • ⟪b i, u x⟫_ℝ ∂μ := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [← b.sum_inner_mul_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hψd, smul_eq_mul, real_inner_comm (b i)]
    _ = ∑ i, ∫ x, lineDeriv ℝ (ψ i : E → ℝ) x v • ⟪b i, u x⟫_ℝ ∂μ :=
        integral_finsetSum _ fun i _ =>
          integrable_lineDeriv_smul_of_locallyIntegrableOn (hw i).locallyIntegrableOn (ψ i) v
    _ = ∑ i, -∫ x, (ψ i : E → ℝ) x • ⟪b i, u' x⟫_ℝ ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (hw i).integral_lineDeriv_smul_eq_neg_integral_smul (ψ i)
    _ = -∫ x, ∑ i, (ψ i : E → ℝ) x • ⟪b i, u' x⟫_ℝ ∂μ := by
        rw [Finset.sum_neg_distrib]
        congr 1
        exact (integral_finsetSum _ fun i _ =>
          (ψ i).integrable_smul (hw i).locallyIntegrableOn_deriv).symm
    _ = -∫ x, ⟪(φ : E → V) x, u' x⟫_ℝ ∂μ := by
        congr 1
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [← b.sum_inner_mul_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hψ, Function.comp_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm (b i)]

end Inner

/-! ### Scaling the direction -/

section SmulDirection

variable [MeasurableSpace E] {μ : Measure E} {u u' : E → F}

/-- The weak derivative is homogeneous in the direction of differentiation. -/
theorem HasWeakLineDerivOn.smul_direction (h : HasWeakLineDerivOn μ Ω u u' v) (c : ℝ) :
    HasWeakLineDerivOn μ Ω u (c • u') (c • v) := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn, h.locallyIntegrableOn_deriv.smul c,
    fun φ => ?_⟩
  simp only [lineDeriv_smul, smul_eq_mul, mul_smul, integral_smul,
    h.integral_lineDeriv_smul_eq_neg_integral_smul φ, Pi.smul_apply, smul_comm _ c, smul_neg]

end SmulDirection

/-! ### Assembling the directions of a basis -/

section Basis

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {u : E → F}

/-- *A weak Fréchet derivative is detected on a basis of directions.* If a candidate
{lean}`U : E → E →L[ℝ] F` is a weak derivative of {lean}`u` in each direction of a basis of
{lean}`E`, it is a weak derivative of {lean}`u` in every direction, since every vector is a finite
linear combination of basis vectors. Local integrability of {lean}`u` is a separate hypothesis
because it is not implied by the basis directions when {lean}`E` is trivial. -/
theorem _root_.Module.Basis.hasWeakFDerivOn_of_forall {ι : Type*} [CompleteSpace F]
    (b : Module.Basis ι ℝ E) {U : E → E →L[ℝ] F} (hu : LocallyIntegrableOn u Ω μ)
    (h : ∀ i, HasWeakLineDerivOn μ Ω u (fun x => U x (b i)) (b i)) :
    HasWeakFDerivOn μ Ω u U := by
  classical
  intro y
  have hy : ∑ i ∈ (b.repr y).support, b.repr y i • b i = y := by
    have hrepr := b.linearCombination_repr y
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
  have key : HasWeakLineDerivOn μ Ω u
      (fun x => ∑ i ∈ (b.repr y).support, b.repr y i • U x (b i))
      (∑ i ∈ (b.repr y).support, b.repr y i • b i) :=
    HasWeakLineDerivOn.sum_direction _ hu fun i _ => by
      simpa [Pi.smul_def] using (h i).smul_direction (b.repr y i)
  have hval : ∀ x, (∑ i ∈ (b.repr y).support, b.repr y i • U x (b i)) = U x y := by
    intro x
    have hUy : U x y = U x (∑ i ∈ (b.repr y).support, b.repr y i • b i) := by rw [hy]
    rw [hUy, map_sum]
    simp
  rw [hy] at key
  exact key.congr_ae_deriv (Filter.Eventually.of_forall hval)

/-- Weak derivatives along a finite basis assemble into a weak Fréchet derivative by summing
against the coordinate functionals. Local integrability of {lean}`u` is required separately for an
empty basis. -/
theorem _root_.Module.Basis.hasWeakFDerivOn_sum_smulRight {ι : Type*} [Fintype ι]
    [FiniteDimensional ℝ E] [CompleteSpace F] (b : Module.Basis ι ℝ E)
    {g : ι → E → F} (hu : LocallyIntegrableOn u Ω μ)
    (hg : ∀ i, HasWeakLineDerivOn μ Ω u (g i) (b i)) :
    HasWeakFDerivOn μ Ω u
      (fun x => ∑ i, (b.coord i).toContinuousLinearMap.smulRight (g i x)) := by
  classical
  apply b.hasWeakFDerivOn_of_forall hu
  intro i
  have h : ∀ x, (∑ j, (b.coord j).toContinuousLinearMap.smulRight (g j x)) (b i) =
      g i x := by
    intro x
    simp [b.coord_apply, b.repr_self, Finsupp.single_apply]
  simpa only [h] using hg i

end Basis

/-- $`C^k` weak derivatives along an orthonormal basis assemble into a $`C^k` weak Fréchet
derivative. Local integrability of {lean}`u` is needed separately when the basis is empty. -/
theorem contDiffOn_sum_innerSL_and_hasWeakFDerivOn
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [OpensMeasurableSpace H] [Fintype ι]
    {b : OrthonormalBasis ι ℝ H} {μ : Measure H} {Ω : Opens H}
    {u : H → ℝ} {G : ι → H → ℝ} {k : ℕ∞ω}
    (hG : ∀ i, ContDiffOn ℝ k (G i) Ω) (hu : LocallyIntegrableOn u Ω μ)
    (hdG : ∀ i, HasWeakLineDerivOn μ Ω u (G i) (b i)) :
    ContDiffOn ℝ k (fun x => ∑ i, G i x • innerSL ℝ (b i)) Ω ∧
      HasWeakFDerivOn μ Ω u (fun x => ∑ i, G i x • innerSL ℝ (b i)) := by
  classical
  have hDb : ∀ i x, (∑ j, G j x • innerSL ℝ (b j)) (b i) = G i x := by
    intro i x
    simp [b.inner_eq_ite]
  refine ⟨ContDiffOn.sum (fun i _ => (hG i).smul contDiffOn_const),
    b.toBasis.hasWeakFDerivOn_of_forall hu ?_⟩
  intro i
  simpa only [OrthonormalBasis.coe_toBasis, hDb] using hdG i

/-- On $`\mathbb{R}`, a weak line derivative $`u' : \mathbb{R} \to F` in direction $`1` lifts via
{lean}`(ContinuousLinearMap.toSpanSingleton ℝ : F → ℝ →L[ℝ] F)` to a weak Fréchet derivative. -/
theorem HasWeakLineDerivOn.hasWeakFDerivOn_toSpanSingleton
    {μ : Measure ℝ} {Ω : Opens ℝ} {u u' : ℝ → F}
    (h : HasWeakLineDerivOn μ Ω u u' 1) :
    HasWeakFDerivOn μ Ω u fun s => ContinuousLinearMap.toSpanSingleton ℝ (u' s) := by
  rw [hasWeakFDerivOn_iff]
  intro r
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, Pi.smul_def, smul_eq_mul, mul_one] using
    h.smul_direction r

/-- On $`\mathbb{R}`, a weak line derivative {lean}`g : Lp F p (μ.restrict Ω)` in direction $`1`
lifts via {lean}`ContinuousLinearMap.toSpanSingletonLIE ℝ F` to a weak Fréchet derivative. -/
theorem HasWeakLineDerivOn.hasWeakFDerivOn_toSpanSingletonLIE_compLp
    {μ : Measure ℝ} {Ω : Opens ℝ} {p : ENNReal}
    {u : ℝ → F} {g : Lp F p (μ.restrict Ω)}
    (h : HasWeakLineDerivOn μ Ω u g 1) :
    HasWeakFDerivOn μ Ω u
      ((ContinuousLinearMap.toSpanSingletonLIE ℝ F).toLinearIsometry.toContinuousLinearMap.compLp
        g) := by
  refine h.hasWeakFDerivOn_toSpanSingleton.congr_ae_deriv ?_
  filter_upwards [(ContinuousLinearMap.toSpanSingletonLIE ℝ F)
    |>.toLinearIsometry.toContinuousLinearMap.coeFn_compLp g] with s hs
  simp only [hs, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, ContinuousLinearMap.toSpanSingletonLIE_apply]

/-! ### Classical derivatives are weak derivatives

This is where the measure is taken to be an additive Haar measure on a finite-dimensional $`E` with
its Borel σ-algebra: Mathlib's integration by parts is available for such a $`\mu`, and it is what
makes the weak derivative of this section the classical one. Translation invariance is sufficient,
not necessary (see _The measure_ in the module docstring). -/

section Classical

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u u' : E → F}

/-- *A classical derivative is a weak derivative.* If {lean}`u` has line derivative $`u'(x)` in the
direction {lean}`v` at every point of the open set {lean}`Ω`, and both {lean}`u` and {lean}`u'` are
locally integrable on {lean}`Ω`, then {lean}`u'` is a weak derivative of {lean}`u` in the direction
{lean}`v` on {lean}`Ω`. Completeness of {lean}`F` is assumed because it is part of
{name}`TauCeti.HasWeakLineDerivOn`.

The proof is Mathlib's integration by parts applied to {lean}`u` against a test function; the
boundary term is absent because the test function has compact support inside {lean}`Ω`. -/
theorem hasWeakLineDerivOn_of_hasLineDerivAt (hu : LocallyIntegrableOn u Ω μ)
    (hu' : LocallyIntegrableOn u' Ω μ) (h : ∀ x ∈ (Ω : Set E), HasLineDerivAt ℝ u (u' x) x v) :
    HasWeakLineDerivOn μ Ω u u' v := by
  refine ⟨‹CompleteSpace F›, hu, hu', fun φ => ?_⟩
  have hφd := φ.contDiff.differentiable (by simp)
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := μ) (f := u) (f' := u') (g := (φ : E → ℝ))
    (g' := fun x => lineDeriv ℝ (φ : E → ℝ) x v) (v := v)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip)
    (by simpa using φ.integrable_smul hu')
    (by simpa using integrable_lineDeriv_smul_of_locallyIntegrableOn hu φ v)
    (by simpa using φ.integrable_smul hu)
    (fun x hx => h x (φ.tsupport_subset hx))
    (fun x _ => (hφd x).lineDifferentiableAt.hasLineDerivAt)
  simpa using key

/-- A constant function has weak derivative $`0` in every direction, for {lean}`μ` an additive Haar
measure on a finite-dimensional {lean}`E` with its Borel σ-algebra: the first sanity check that
{name}`TauCeti.HasWeakLineDerivOn` is not vacuous. Translation invariance of {lean}`μ` is sufficient
but not necessary (only the weight on {lean}`Ω` matters), and some such hypothesis is needed:
against a weighted measure a constant pairs with $`\partial_v` of the weight. -/
theorem hasWeakLineDerivOn_const (c : F) :
    HasWeakLineDerivOn μ Ω (fun _ => c) (fun _ => 0) v :=
  hasWeakLineDerivOn_of_hasLineDerivAt (locallyIntegrableOn_const c) locallyIntegrableOn_zero
    fun x _ => (hasFDerivAt_const c x).hasLineDerivAt v

/-- A constant function has weak Fréchet derivative zero against an additive Haar measure. -/
theorem hasWeakFDerivOn_const (c : F) :
    HasWeakFDerivOn μ Ω (fun _ ↦ c) (fun _ ↦ 0) := fun v ↦ by
  simpa only [zero_apply] using
    hasWeakLineDerivOn_const (μ := μ) (Ω := Ω) (v := v) c

/-- *A classical Fréchet derivative is a weak one.* If {lean}`u` is differentiable at every point of
the open set {lean}`Ω`, and {lean}`fderiv ℝ u` is locally integrable on {lean}`Ω`, then
{lean}`fderiv ℝ u` is a weak derivative of {lean}`u` on {lean}`Ω`. Local integrability of {lean}`u`
is automatic, since {lean}`u` is continuous. -/
theorem hasWeakFDerivOn_of_differentiableOn
    (hu' : LocallyIntegrableOn (fderiv ℝ u) Ω μ)
    (h : ∀ x ∈ (Ω : Set E), DifferentiableAt ℝ u x) :
    HasWeakFDerivOn μ Ω u (fderiv ℝ u) := fun v =>
  hasWeakLineDerivOn_of_hasLineDerivAt
    (ContinuousOn.locallyIntegrableOn (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      Ω.isOpen.measurableSet)
    (by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hu')
    fun x hx => (h x hx).hasFDerivAt.hasLineDerivAt v

/-- A map that agrees, on {lean}`Ω`, with a continuous linear map {lean}`A` has the constant weak
derivative {lean}`A` on {lean}`Ω`. -/
theorem hasWeakFDerivOn_of_eqOn_continuousLinearMap {A : E →L[ℝ] F} (hu : Set.EqOn u A Ω) :
    HasWeakFDerivOn μ Ω u (fun _ => A) := fun v =>
  hasWeakLineDerivOn_of_hasLineDerivAt
    ((A.continuous.continuousOn.congr hu).locallyIntegrableOn Ω.isOpen.measurableSet)
    (locallyIntegrableOn_const (A v)) fun _ hx =>
      (A.hasFDerivAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) hu)).hasLineDerivAt v

/-- *A $`C^1` function is weakly differentiable*, with weak derivative its classical one. Only
differentiability inside the open set {lean}`Ω` is used. -/
theorem _root_.ContDiffOn.hasWeakFDerivOn_fderiv (hu : ContDiffOn ℝ 1 u Ω) :
    HasWeakFDerivOn μ Ω u (fderiv ℝ u) :=
  hasWeakFDerivOn_of_differentiableOn
    ((hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn
      Ω.isOpen.measurableSet)
    fun _ hx => (hu.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)

end Classical

/-! ### $`C^1` functions and test functions are weakly differentiable

A function of class $`C^1` on $`\Omega`, and in particular a test function, has its classical
derivative as a weak one. On an inner product space the derivative is recorded through its Riesz
representative, the gradient, which is the form in which the Sobolev spaces consume it. -/

section TestFunction

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

open scoped Gradient InnerProductSpace

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- *A weak gradient is locally integrable.* If {lean}`E` is finite dimensional and the functionals
$`\langle g(x), \cdot \rangle` form a weak derivative of {lean}`u` on {lean}`Ω`, then the vector
field {lean}`g` is locally integrable on {lean}`Ω`. -/
theorem HasWeakFDerivOn.locallyIntegrableOn_gradient {u : E → ℝ} {g : E → E}
    (h : HasWeakFDerivOn μ Ω u fun x => innerSL ℝ (g x)) : LocallyIntegrableOn g Ω μ := by
  simpa only [Function.comp_def, InnerProductSpace.toDualSymmL_apply,
    InnerProductSpace.toDual_symm_innerSL] using
    InnerProductSpace.toDualSymmL.locallyIntegrableOn_comp h.locallyIntegrableOn_deriv

/-- *A $`C^1` function is weakly differentiable*, with weak derivative the continuous linear
functional represented by its classical gradient. Only differentiability inside the open set
{lean}`Ω` is used. -/
theorem hasWeakFDerivOn_gradient_of_contDiffOn {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    HasWeakFDerivOn μ Ω u fun x => innerSL ℝ (∇ u x) := by
  rw [show (fun x => innerSL ℝ (∇ u x)) = fderiv ℝ u from funext fun _ => toDual_gradient]
  exact hu.hasWeakFDerivOn_fderiv

/-- *A test function is weakly differentiable*, with weak derivative the continuous linear
functional represented by its gradient. -/
theorem hasWeakFDerivOn_testFunction (φ : 𝓓(Ω, ℝ)) :
    HasWeakFDerivOn μ Ω (φ : E → ℝ) fun x => innerSL ℝ (∇ (φ : E → ℝ) x) :=
  hasWeakFDerivOn_gradient_of_contDiffOn (φ.contDiff.of_le (by simp)).contDiffOn

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The gradient of a test function vanishes off its support, so pairing a field {lean}`g` with it
over any set {lean}`s` containing that support is the same as over the whole space. -/
theorem _root_.TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient
    (φ : 𝓓(Ω, ℝ)) (g : E → E) {s : Set E} (hs : tsupport (φ : E → ℝ) ⊆ s) :
    ∫ x in s, ⟪g x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = ∫ x, ⟪g x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [gradient, fderiv_of_notMem_tsupport ℝ fun h => hx (hs h)]

end TestFunction

/-! ### Uniqueness -/

section Uniqueness

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} {u : E → F}

/-- *A weak derivative is unique almost everywhere.* Two weak derivatives of {lean}`u` in the same
direction on {lean}`Ω` agree almost everywhere on {lean}`Ω`.

Local integrability of the derivatives and completeness of {lean}`F` are not hypotheses, because
{name}`TauCeti.HasWeakLineDerivOn` carries them. -/
theorem HasWeakLineDerivOn.ae_eq {u₁' u₂' : E → F} (h₁ : HasWeakLineDerivOn μ Ω u u₁' v)
    (h₂ : HasWeakLineDerivOn μ Ω u u₂' v) : u₁' =ᵐ[μ.restrict Ω] u₂' := by
  have := h₁.completeSpace
  apply Distribution.ofFun_injective (n := ⊤)
    h₁.locallyIntegrableOn_deriv h₂.locallyIntegrableOn_deriv
  ext φ
  rw [Distribution.ofFun_apply h₁.locallyIntegrableOn_deriv,
    Distribution.ofFun_apply h₂.locallyIntegrableOn_deriv]
  exact neg_injective
    ((h₁.integral_lineDeriv_smul_eq_neg_integral_smul φ).symm.trans
      (h₂.integral_lineDeriv_smul_eq_neg_integral_smul φ))

/-- *A weak derivative vanishes where the function does.* If {lean}`u` has weak derivative
{lean}`u'` in the direction {lean}`v` on {lean}`Ω` and {lean}`u` vanishes almost everywhere on
$`\Omega \cap t` for an open set {lean}`t`, then so does {lean}`u'`. The set {lean}`t` need not lie
in {lean}`Ω`. With $`t = K^c` for a closed set $`K`, this supplies the vanishing of the derivative
required by the relative extension by zero
{name (scope := "TauCeti.Analysis.Sobolev.CompactSupport")}`TauCeti.HasWeakLineDerivOn.indicator_of_isClosed`.
-/
theorem HasWeakLineDerivOn.ae_eq_zero_of_isOpen {u' : E → F}
    (h : HasWeakLineDerivOn μ Ω u u' v) {t : Set E} (ht : IsOpen t)
    (hu : ∀ᵐ x ∂μ.restrict Ω, x ∈ t → u x = 0) :
    ∀ᵐ x ∂μ.restrict Ω, x ∈ t → u' x = 0 := by
  have := h.completeSpace
  let W : Opens E := Ω ⊓ ⟨t, ht⟩
  have hWm : MeasurableSet (W : Set E) := W.isOpen.measurableSet
  have huW : u =ᵐ[μ.restrict W] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inf_le_left hu, ae_restrict_mem hWm]
      with x hx hxW using hx hxW.2
  have hW := (ae_restrict_iff' hWm).1
    (((h.mono inf_le_left).congr_ae huW).ae_eq hasWeakLineDerivOn_zero)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, ae_restrict_of_ae hW]
    with x hxΩ hx hxt using hx ⟨hxΩ, hxt⟩

/-- *A weak derivative vanishes off the support.* If {lean}`Du` is a weak derivative of {lean}`u` on
{lean}`Ω`, then for every direction {lean}`c`, $`Du(x)(c) = 0` for almost every $`x \in \Omega`
outside the support of {lean}`u`. -/
theorem HasWeakFDerivOn.ae_apply_eq_zero_of_notMem_tsupport {Du : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u Du) (c : E) : ∀ᵐ x ∂μ.restrict Ω, x ∉ tsupport u → Du x c = 0 :=
  (h.hasWeakLineDerivOn c).ae_eq_zero_of_isOpen (isClosed_tsupport u).isOpen_compl
    (.of_forall fun _ hx => image_eq_zero_of_notMem_tsupport hx)

/-- *A weak derivative vanishes off the support.* If {lean}`Du` is a weak derivative of {lean}`u` on
{lean}`Ω`, then $`Du(x) = 0` for almost every $`x \in \Omega` outside the support of {lean}`u`. This
is the direction-free form of {name}`TauCeti.HasWeakFDerivOn.ae_apply_eq_zero_of_notMem_tsupport`.
-/
theorem HasWeakFDerivOn.ae_eq_zero_of_notMem_tsupport {Du : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u Du) : ∀ᵐ x ∂μ.restrict Ω, x ∉ tsupport u → Du x = 0 := by
  let b := Module.finBasis ℝ E
  filter_upwards [ae_all_iff.2 fun i ↦ h.ae_apply_eq_zero_of_notMem_tsupport (b i)] with x hx hxu
  exact ContinuousLinearMap.coe_injective (b.ext fun i ↦ by simp [hx i hxu])

/-- *A weak Fréchet derivative is unique almost everywhere.* Two weak derivatives of {lean}`u` on
{lean}`Ω` agree almost everywhere on {lean}`Ω`.

The directional statement {name}`TauCeti.HasWeakLineDerivOn.ae_eq` is applied along the finitely
many vectors of a basis of {lean}`E`, and the resulting almost-everywhere statements are
intersected. -/
theorem HasWeakFDerivOn.ae_eq {U₁ U₂ : E → E →L[ℝ] F} (h₁ : HasWeakFDerivOn μ Ω u U₁)
    (h₂ : HasWeakFDerivOn μ Ω u U₂) : U₁ =ᵐ[μ.restrict Ω] U₂ := by
  set b := Module.finBasis ℝ E
  have hcoord : ∀ i, (fun x => U₁ x (b i)) =ᵐ[μ.restrict Ω] fun x => U₂ x (b i) :=
    fun i => (h₁ (b i)).ae_eq (h₂ (b i))
  filter_upwards [Filter.eventually_all.2 hcoord] with x hx
  exact ContinuousLinearMap.coe_injective (b.ext fun i => hx i)

end Uniqueness

/-! ### The weak derivative of a classically differentiable function -/

section Comparison

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {u u' : E → F}

/-- *The weak derivative of a classically differentiable function is the classical one.* If
{lean}`u` has a line derivative in the direction {lean}`v` at every point of {lean}`Ω`, and that
line derivative is locally integrable on {lean}`Ω`, then any weak derivative of {lean}`u` in that
direction agrees with it almost everywhere on {lean}`Ω`. Local integrability of {lean}`u` itself and
completeness of {lean}`F` are not hypotheses here: they are already part of {lean}`h`.

Combined with {name}`TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt`, this says that the weak
derivative extends the classical one without changing it where the classical one exists. -/
theorem HasWeakLineDerivOn.ae_eq_lineDeriv (h : HasWeakLineDerivOn μ Ω u u' v)
    (hd : LocallyIntegrableOn (fun x => lineDeriv ℝ u x v) Ω μ)
    (hdiff : ∀ x ∈ (Ω : Set E), LineDifferentiableAt ℝ u x v) :
    u' =ᵐ[μ.restrict Ω] fun x => lineDeriv ℝ u x v :=
  have := h.completeSpace
  h.ae_eq (hasWeakLineDerivOn_of_hasLineDerivAt h.locallyIntegrableOn hd
    fun x hx => (hdiff x hx).hasLineDerivAt)

/-- *The weak Fréchet derivative of a differentiable function is {name}`fderiv`.* If {lean}`u` is
differentiable at every point of {lean}`Ω` and {lean}`fderiv ℝ u` is locally integrable on
{lean}`Ω`, then any weak Fréchet derivative of {lean}`u` agrees with {lean}`fderiv ℝ u` almost
everywhere on {lean}`Ω`. Local integrability of {lean}`u` itself and completeness of {lean}`F` are
not hypotheses here: they are already part of {lean}`h`. -/
theorem HasWeakFDerivOn.ae_eq_fderiv {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U)
    (hd : LocallyIntegrableOn (fderiv ℝ u) Ω μ)
    (hdiff : ∀ x ∈ (Ω : Set E), DifferentiableAt ℝ u x) :
    U =ᵐ[μ.restrict Ω] fderiv ℝ u :=
  have := h.completeSpace
  h.ae_eq (hasWeakFDerivOn_of_differentiableOn hd hdiff)

end Comparison

end TauCeti
