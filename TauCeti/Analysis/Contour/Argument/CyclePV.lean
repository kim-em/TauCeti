/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.HungerbuhlerWasem
public import TauCeti.Analysis.Contour.Residue.LogDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The argument principle for a cycle running through the zeros

The argument principle in the form that tolerates zeros and poles *on* the contour. For $`f` whose
zeros and poles in an open $`U` all lie in a finite $`S`, and a closed curve $`\gamma` in $`U`,
null-homologous there and based off $`S`, the Cauchy principal value of the logarithmic integral is

$`\operatorname{p.v.}\oint_\gamma \frac{f'}{f} = 2\pi i \sum_{z \in S} n_z(\gamma) \cdot \operatorname{ord}_z f`,

with the generalized (non-integer) winding numbers as weights. The curve is a piecewise-$`C^1`
_immersion_, in either orientation, or, on $`[a, b]` with $`a \le b`, a piecewise-$`C^1` curve that
_stops_: its derivative vanishes at only finitely many $`t`, among them every point where it is not
differentiable, and at each of these its unit tangent $`\|\gamma'\|^{-1} \cdot \gamma'` has a limit
from the right unless $`t = b`, and from the left unless $`t = a`. Where
{name (scope := "TauCeti.Analysis.Contour.Argument.Cycle")}`TauCeti.Contour.argumentPrinciple_nullHomologous`
requires $`\gamma` to avoid $`S` and produces an ordinary integral, here $`\gamma` may run through
the points of $`S` — a zero on the contour is a pole of $`f'/f` on the contour, so the integral
exists only as a principal value, and the point contributes its order weighted by a winding number
that need not be an integer. In the standard configuration — a positively oriented curve with a
single smooth branch through the point — that weight is $`1/2`; in general the generalized winding
number at such a point is the average of the two ordinary winding numbers on either side of the
branch, so any $`k \pm 1/2` occurs.

The proof is the Hungerbühler–Wasem residue theorem in its simple-pole regime
({name}`TauCeti.Contour.hungerbuhlerWasem_residueTheorem_of_simple_poles`, and
{name}`TauCeti.Contour.hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On_of_simple_poles` for a
curve that stops) applied to $`\operatorname{logDeriv}(f)`, whose residues, weighted by the winding
numbers, sum to the order count ({name}`TauCeti.Contour.sum_mul_residue_logDeriv`). What that regime
asks for is that $`\operatorname{logDeriv}(f)` have at worst a simple pole at each point of $`S` on
the curve, which {name}`TauCeti.Contour.neg_one_le_meromorphicOrderAt_logDeriv` gives at every point
of $`S`: HW's conditions (A′) and (B) are then automatic, so no regularity hypothesis beyond that of
the curve survives into the statement. That bound is not an extra assumption on $`f` but a fact
about logarithmic derivatives — $`f'/f` has a simple pole at a zero or pole of $`f` whatever the
order there — which is why the hypotheses below are those of the classical statement with the
avoidance dropped.

A curve that stops, also at a point of $`S`, is covered through its arclength parametrization, a
piecewise-$`C^1` immersion with the same trace
({name}`TauCeti.IsPiecewiseC1On.isPwC1ImmersionOn_naturalParameterization`), along which conditions
(A′) and (B) hold at simple poles too.

## Main results

* {forward}`TauCeti.Contour.hasCauchyPV_logDeriv_nullHomologous` — the principal-value argument
  principle for a closed immersion through the zeros.
* {forward}`TauCeti.Contour.hasCauchyPV_logDeriv_nullHomologous_of_isPiecewiseC1On` — the same for a
  closed piecewise-$`C^1` curve that stops finitely often, with limiting directions.

## Provenance

Adapted from the AINTLIB [LeanModularForms](https://github.com/CBirkbeck/AINTLIB) valence-formula
development, whose ForMathlib/GeneralizedResidueTheory/Residue.lean and
…/Residue/GeneralizedTheoremBase.lean apply the generalized residue theorem to
$`\operatorname{logDeriv}(f)`; here stated against Mathlib's {name}`meromorphicOrderAt` and curves
given as raw functions $`\gamma : \mathbb{R} \to \mathbb{C}`.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997.
-/

public section

open Filter Set Topology

namespace TauCeti.Contour

/-- *The argument principle for a cycle running through the zeros.* For {lean}`f` analytic and
non-vanishing on {lean}`U` off a finite {lean}`S`, meromorphic of order {lean}`ord` at each point of
{lean}`S` lying in {lean}`U`, and a closed piecewise-$`C^1` immersion {lean}`γ` in {lean}`U`,
null-homologous there and based off {lean}`S`,

$`\operatorname{p.v.}\oint_\gamma \frac{f'}{f} = 2\pi i \sum_{z \in S} n_z(\gamma) \cdot \operatorname{ord}(z)`.

Unlike
{name (scope := "TauCeti.Analysis.Contour.Argument.Cycle")}`TauCeti.Contour.argumentPrinciple_nullHomologous`,
the curve is free to pass through the points of {lean}`S`: where the order is nonzero $`f'/f` then
has a pole on the contour, the integral exists only as a principal value, and the generalized
winding number supplies the weight, which need not be an integer — $`1/2` in the standard
configuration of a positively oriented curve with a single smooth branch through the point. Of the
curve, only the endpoint {lean}`γ a` is required to avoid {lean}`S`; that restriction is inherited
from the Hungerbühler–Wasem theorem, not from the principal value, which excises symmetrically about
each singularity.

Nothing is asked of {lean}`f` at a point of {lean}`S` outside {lean}`U`: null-homology forces the
winding number there to vanish, so such a term drops out whatever {lean}`ord` says. {lean}`S` may
equally list regular non-vanishing points of {lean}`f`, whose order is $`0`. For a curve that stops,
see {forward}`TauCeti.Contour.hasCauchyPV_logDeriv_nullHomologous_of_isPiecewiseC1On`. -/
theorem hasCauchyPV_logDeriv_nullHomologous {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} {ord : ℂ → ℤ}
    (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    {γ : ℝ → ℂ} {a b : ℝ} (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous γ a b U) :
    HasCauchyPV γ a b (logDeriv f)
      (2 * (Real.pi : ℂ) * Complex.I * ∑ z ∈ S, windingNumber γ a b z * (ord z : ℂ)) := by
  rw [← sum_mul_residue_logDeriv hmero hord fun s _ ↦ isNullHomologous_iff.mp hnull s]
  exact hungerbuhlerWasem_residueTheorem_of_simple_poles hU S γ a b hγ_imm hclosed hγa hγU
    (fun z hz ↦ ((hoff z hz.1 hz.2).1.logDeriv
      (hoff z hz.1 hz.2).2).differentiableAt.differentiableWithinAt)
    (fun s hs ⟨t, ht, hts⟩ ↦ (hmero s hs (hts ▸ hγU t ht)).logDeriv) hnull
    fun s hs ⟨t, ht, hts⟩ ↦ neg_one_le_meromorphicOrderAt_logDeriv (hmero s hs (hts ▸ hγU t ht))

/-- *The argument principle for a curve that stops, running through the zeros.* For {lean}`f`
analytic and non-vanishing on {lean}`U` off a finite {lean}`S`, meromorphic of order {lean}`ord` at
each point of {lean}`S` lying in {lean}`U`, and a closed piecewise-$`C^1` curve {lean}`γ` on
$`[a, b]`, $`a \le b`, in {lean}`U`, null-homologous there and based off {lean}`S`, with
$`\operatorname{deriv}(\gamma, t) = 0` for only finitely many $`t \in [a, b]`, among them every
point where {lean}`γ` is not differentiable, at each of which the unit tangent
$`\|\gamma'\|^{-1} \cdot \gamma'` has a limit from the right if $`t < b`, and from the left if
$`a < t`,

$`\operatorname{p.v.}\oint_\gamma \frac{f'}{f} = 2\pi i \sum_{z \in S} n_z(\gamma) \cdot \operatorname{ord}(z)`.

The curve may stop also at the points of {lean}`S`. The immersion form, in either orientation, is
{name}`TauCeti.Contour.hasCauchyPV_logDeriv_nullHomologous`. -/
theorem hasCauchyPV_logDeriv_nullHomologous_of_isPiecewiseC1On {f : ℂ → ℂ} {S : Finset ℂ}
    {U : Set ℂ} {ord : ℂ → ℤ} (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : IsPiecewiseC1On γ a b)
    (hZ : {t ∈ Icc a b | deriv γ t = 0}.Finite)
    (hright : ∀ t ∈ Ico a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] t) (𝓝 v))
    (hleft : ∀ t ∈ Ioc a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] t) (𝓝 v))
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous γ a b U) :
    HasCauchyPV γ a b (logDeriv f)
      (2 * (Real.pi : ℂ) * Complex.I * ∑ z ∈ S, windingNumber γ a b z * (ord z : ℂ)) := by
  rw [← sum_mul_residue_logDeriv hmero hord fun s _ ↦ isNullHomologous_iff.mp hnull s]
  exact hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On_of_simple_poles hU S γ hab hγ hZ
    hright hleft hclosed hγa hγU
    (fun z hz ↦ ((hoff z hz.1 hz.2).1.logDeriv
      (hoff z hz.1 hz.2).2).differentiableAt.differentiableWithinAt)
    (fun s hs ⟨t, ht, hts⟩ ↦ (hmero s hs (hts ▸ hγU t ht)).logDeriv) hnull
    fun s hs ⟨t, ht, hts⟩ ↦ neg_one_le_meromorphicOrderAt_logDeriv (hmero s hs (hts ▸ hγU t ht))

end TauCeti.Contour

end
