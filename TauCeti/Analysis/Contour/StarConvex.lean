/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Argument.Cycle
public import TauCeti.Analysis.Contour.Argument.CyclePV
public import TauCeti.Analysis.Contour.Cauchy.HomologyFormula
public import TauCeti.Analysis.Contour.Cycle.HungerbuhlerWasem
public import TauCeti.Analysis.Contour.Winding.StarConvex
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.StarConvex
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import scripts.DocRoles

set_option doc.verso true

/-!
# Contour integration in a star-shaped domain

The homology Cauchy theorem and the residue theorems are stated for a cycle that is
*null-homologous* in the domain of holomorphy. That hypothesis is the right one — it is exactly
what the proofs need — but it is not the one an application arrives with. An application arrives
with an open disc, half-plane, strip, open rectangle or slit plane, or with a convex open
neighborhood of a rectangle or triangle, and a contour drawn inside it.

{name}`AbsolutelyContinuousOnInterval.isNullHomologous_of_starConvex` closes that gap: a closed
absolutely continuous curve in a set that is star-shaped about some point is null-homologous there.
The statements below about piecewise-$`C^1` curves, immersions or curves that stop, use it too, such
a curve being absolutely continuous, and the statements about cycles use
{name}`TauCeti.Contour.Cycle.isNullHomologous_of_starConvex`. This file records the resulting
statements, in which star-shapedness of the domain discharges the null-homology hypothesis:

* Cauchy's theorem $`\oint_\gamma f = 0`, for an absolutely continuous curve and for a cycle, and
  its {name}`Metric.ball` case;
* Cauchy's integral formula $`n_z(\gamma) \cdot f(z) = (2\pi i)^{-1} \oint_\gamma f/(\cdot - z)` in
  every derivative order, for a curve, and its {name}`Metric.ball` case;
* the classical residue theorem
  $`\oint_\gamma f = 2\pi i \cdot \sum_s n_s(\gamma) \cdot \operatorname{Res}_s f` for isolated
  singularities off the curve, for a curve and for a cycle;
* the argument principle, in the ordinary and the principal-value (zeros *on* the curve) forms,
  for a curve, the principal-value form also for a curve that stops;
* the Hungerbühler–Wasem generalized residue theorem in its unconditional simple-pole regime,
  singularities on the curve included, for a curve and for a cycle, together with the half-residue
  case.

In each the hypothesis {forward_lean (ns := TauCeti.Contour.Cycle)}`IsNullHomologous` disappears,
replaced by star-shapedness of the ambient domain. Star-shapedness is a hypothesis on the _domain_,
not on the curve, and it discharges null-homology only: each statement keeps the remaining
hypotheses of its null-homologous counterpart. The domain is open, the curve is closed and contained
in it, the integral formulas are evaluated at a point off the curve, and the residue theorem and the
argument principle for singularities off the curve ask the curve to avoid the singular set. The
regularity of the curve is also that of the counterpart: absolute continuity for Cauchy's theorem,
for Cauchy's integral formula in every derivative order, and for the residue theorem and the
argument principle with singularities off the curve, and, where a principal value is taken, the
immersion regularity, or for the argument principle that of a curve that stops finitely often, with
limiting directions.

The other route to null-homology is
{name (scope := "TauCeti.Analysis.Contour.Cauchy.Homotopy")}`AbsolutelyContinuousOnInterval.isNullHomologous_of_pathHomotopy_refl`,
for an absolutely continuous loop that is contracted inside the domain. For such loops the relation
is one-way: a star-shaped domain contracts, so every loop in it is null-homotopic there and the
homotopy hypothesis is implied. The value of the statements below is that the caller never has to
build that homotopy. Conversely the homotopy route reaches strictly more domains, at the cost of
exhibiting the contraction.

A convex $`\Omega` is star-shaped about any of its points; a caller holding a proof hconv of
{forward_lean (ns := TauCeti.Contour)}`Convex ℝ Ω` and a curve in $`\Omega` supplies
{name}`Convex.starConvex` (written hconv.starConvex) applied to hγΩ a {name}`Set.left_mem_uIcc`
(written left_mem_uIcc), and the {name}`Metric.ball` statements below do exactly that.

## Discs and half-planes

The disc statements {forward}`TauCeti.Contour.cauchyTheorem_ball` and
{forward}`TauCeti.Contour.cauchyIntegralFormula_ball`, with the star-shaped statements they
specialise, complement Mathlib's disc statements. Mathlib's disc Cauchy theory integrates over the
bounding circle of a disc, for a function continuous on the closed disc and holomorphic inside it.
The statements here integrate along closed absolutely continuous curves inside the open disc, for a
function holomorphic on it, and the integral formula holds at the points off the curve. The residue
and argument statements make the null-homologous residue theorems, argument principle and
Hungerbühler–Wasem theorem applicable to the classical settings — poles inside a circle, a simple
pole _on_ the contour contributing the half-residue, an improper integral along the real axis —
which are posed on a disc or a half-plane, both star-shaped.

## Main results

* {forward}`TauCeti.Contour.cauchyTheorem_starConvex`,
  {forward}`TauCeti.Contour.cauchyIntegralFormula_starConvex` — Cauchy's theorem and integral
  formula on a star-shaped open set.
* {forward}`TauCeti.Contour.classicalResidueTheorem_starConvex`,
  {forward}`TauCeti.Contour.argumentPrinciple_starConvex` — the residue theorem and the argument
  principle there.
* {forward}`TauCeti.Contour.hasCauchyPV_logDeriv_starConvex`,
  {forward}`TauCeti.Contour.hasCauchyPV_logDeriv_starConvex_of_isPiecewiseC1On`,
  {forward}`TauCeti.Contour.hungerbuhlerWasem_residueTheorem_of_simple_poles_starConvex` — the
  principal-value statements, whose singularities may lie on the curve.
* {forward}`TauCeti.Contour.Cycle.cauchyTheorem_starConvex`,
  {forward}`TauCeti.Contour.Cycle.classicalResidueTheorem_starConvex`,
  {forward}`TauCeti.Contour.Cycle.hungerbuhlerWasem_residueTheorem_of_simple_poles_starConvex` — the
  cycle forms.

## Provenance

No formalization is vendored: each statement is its null-homologous counterpart with the
null-homology discharged by {name}`AbsolutelyContinuousOnInterval.isNullHomologous_of_starConvex`
for a curve, a piecewise-$`C^1` curve being absolutely continuous, and by
{name}`TauCeti.Contour.Cycle.isNullHomologous_of_starConvex` for a cycle.

## References

* S. Lang, _Complex Analysis_ (GTM 103), Ch. IV — Cauchy's theorem on a convex, indeed on a
  star-shaped, set.
* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 — Theorem 3.3, the principal-value statements below.
-/

public section

open Complex Filter MeasureTheory Set Topology

open scoped Interval Real

namespace TauCeti.Contour

variable {f : ℂ → ℂ} {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ}

/-- *Cauchy's theorem on a star-shaped open set.* A function holomorphic on an open set that is
star-shaped about some point integrates to zero along every closed absolutely continuous curve
contained in that set. In particular this holds for every closed piecewise-$`C^1` curve in it
({name}`TauCeti.IsPiecewiseC1On.absolutelyContinuousOnInterval`).

This is the homology Cauchy theorem {name}`TauCeti.Contour.homologyCauchyTheorem` with its
null-homology hypothesis discharged by star-shapedness, and it is the form in which Cauchy's
theorem is usually applied: on an open disc, half-plane, strip, open rectangle, or slit plane. -/
theorem cauchyTheorem_starConvex (hstar : StarConvex ℝ x Ω) (hopen : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (hclosed : γ a = γ b) :
    ∫ t in a..b, deriv γ t • f (γ t) = 0 :=
  homologyCauchyTheorem hopen γ a b hγ hγΩ hclosed hf
    (hγ.isNullHomologous_of_starConvex hstar hclosed hγΩ)

/-- *Cauchy's theorem on a disc* — the {name}`Metric.ball` case of
{name}`TauCeti.Contour.cauchyTheorem_starConvex`: a function holomorphic on a disc integrates to
zero along every closed absolutely continuous curve inside it. -/
theorem cauchyTheorem_ball {c : ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball c r))
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγr : ∀ t ∈ uIcc a b, γ t ∈ Metric.ball c r)
    (hclosed : γ a = γ b) :
    ∫ t in a..b, deriv γ t • f (γ t) = 0 :=
  cauchyTheorem_starConvex ((convex_ball c r).starConvex (hγr a left_mem_uIcc))
    Metric.isOpen_ball hf hγ hγr hclosed

/-- *Cauchy's integral formula on a star-shaped open set, for the {lean}`k`-th derivative.* For
{lean}`f` holomorphic on an open {lean}`Ω` star-shaped about {lean}`x`, a closed absolutely
continuous curve {lean}`γ` in {lean}`Ω`, and {lean}`z` off the curve,

$`\int_a^b \gamma'(t) \cdot \frac{f(\gamma(t))}{(\gamma(t) - z)^{k+1}}\,dt = 2\pi i \cdot n_z(\gamma) \cdot f^{(k)}(z) / k!`.
-/
theorem cauchyIntegralFormula_iteratedDeriv_starConvex {z : ℂ} (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ z) (k : ℕ) :
    ∫ t in a..b, deriv γ t • (f (γ t) / (γ t - z) ^ (k + 1))
      = 2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b z *
          (iteratedDeriv k f z / (k.factorial : ℂ)) :=
  cauchyIntegralFormula_iteratedDeriv_nullHomologous hopen hf hγ hγΩ hclosed
    (hγ.isNullHomologous_of_starConvex hstar hclosed hγΩ) hoff k

/-- *Cauchy's integral formula on a star-shaped open set.* For {lean}`f` holomorphic on an open
{lean}`Ω` star-shaped about {lean}`x`, a closed absolutely continuous curve {lean}`γ` in {lean}`Ω`,
and {lean}`z` off the curve,

$`\int_a^b \gamma'(t) \cdot \frac{f(\gamma(t))}{\gamma(t) - z}\,dt = 2\pi i \cdot n_z(\gamma) \cdot f(z)`.
-/
theorem cauchyIntegralFormula_starConvex {z : ℂ} (hstar : StarConvex ℝ x Ω) (hopen : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ z) :
    ∫ t in a..b, deriv γ t • (f (γ t) / (γ t - z))
      = 2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b z * f z :=
  cauchyIntegralFormula_nullHomologous hopen hf hγ hγΩ hclosed
    (hγ.isNullHomologous_of_starConvex hstar hclosed hγΩ) hoff

/-- *Cauchy's integral formula on a disc, for the {lean}`k`-th derivative* — the {name}`Metric.ball`
case of {name}`TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_starConvex`, for a closed
absolutely continuous curve inside the disc and a point off the curve. -/
theorem cauchyIntegralFormula_iteratedDeriv_ball {c : ℂ} {r : ℝ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγr : ∀ t ∈ uIcc a b, γ t ∈ Metric.ball c r) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ z) (k : ℕ) :
    ∫ t in a..b, deriv γ t • (f (γ t) / (γ t - z) ^ (k + 1))
      = 2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b z *
          (iteratedDeriv k f z / (k.factorial : ℂ)) :=
  cauchyIntegralFormula_iteratedDeriv_starConvex
    ((convex_ball c r).starConvex (hγr a left_mem_uIcc)) Metric.isOpen_ball hf hγ hγr hclosed hoff k

/-- *Cauchy's integral formula on a disc* — the {name}`Metric.ball` case of
{name}`TauCeti.Contour.cauchyIntegralFormula_starConvex`, for a closed absolutely continuous curve
inside the disc and a point off the curve. -/
theorem cauchyIntegralFormula_ball {c : ℂ} {r : ℝ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγr : ∀ t ∈ uIcc a b, γ t ∈ Metric.ball c r) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ uIcc a b, γ t ≠ z) :
    ∫ t in a..b, deriv γ t • (f (γ t) / (γ t - z))
      = 2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b z * f z :=
  cauchyIntegralFormula_starConvex ((convex_ball c r).starConvex (hγr a left_mem_uIcc))
    Metric.isOpen_ball hf hγ hγr hclosed hoff

/-- *The classical residue theorem on a star-shaped open set.* Let {lean}`Ω` be open and star-shaped
about {lean}`x`, {lean}`S` a finite set, {lean}`f` holomorphic on $`\Omega \setminus S` with values
in a complex normed space, and let {lean}`γ` be a closed absolutely continuous curve in {lean}`Ω`
avoiding {lean}`S`. Then

$`\int_a^b \gamma'(t) \cdot f(\gamma(t))\,dt = 2\pi i \cdot \sum_{s \in S} n_s(\gamma) \cdot \operatorname{Res}_s f`.

Unlike
{name (scope := "TauCeti.Analysis.Contour.Residue.Theorem")}`TauCeti.Contour.classicalResidueTheorem_circle`,
the curve is arbitrary and the points of {lean}`S` need not be enclosed: a point of {lean}`S` in a
component of the complement that {lean}`γ` does not wind around simply gets weight $`0`. -/
theorem classicalResidueTheorem_starConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {S : Finset ℂ} (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) (hf : DifferentiableOn ℂ f (Ω \ (↑S : Set ℂ)))
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω)
    (hclosed : γ a = γ b) (hoff : ∀ t ∈ uIcc a b, γ t ∉ (↑S : Set ℂ)) :
    ∫ t in a..b, deriv γ t • f (γ t)
      = (2 * (Real.pi : ℂ) * Complex.I) • ∑ s ∈ S, windingNumber γ a b s • residue f s :=
  classicalResidueTheorem_nullHomologous hopen hf hγ hγΩ hclosed hoff
    (hγ.isNullHomologous_of_starConvex hstar hclosed hγΩ)

/-- *The argument principle on a star-shaped open set.* For {lean}`f` analytic and non-vanishing on
an open {lean}`Ω` star-shaped about {lean}`x`, off a finite {lean}`S`, meromorphic of order
{lean}`ord` at each point of {lean}`S` lying in {lean}`Ω`, and a closed absolutely continuous curve
{lean}`γ` in {lean}`Ω` avoiding {lean}`S`,

$`\int_a^b \gamma'(t) \cdot (f'/f)(\gamma(t))\,dt = 2\pi i \cdot \sum_{z \in S} n_z(\gamma) \cdot \operatorname{ord}(z)`,

the winding-weighted count of the zeros and poles of {lean}`f`. -/
theorem argumentPrinciple_starConvex {S : Finset ℂ} {ord : ℂ → ℤ} (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) (hoffS : ∀ z ∈ Ω, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ Ω → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω)
    (hclosed : γ a = γ b) (hγoff : ∀ t ∈ uIcc a b, γ t ∉ (↑S : Set ℂ)) :
    ∫ t in a..b, deriv γ t • logDeriv f (γ t)
      = 2 * (Real.pi : ℂ) * Complex.I * ∑ z ∈ S, windingNumber γ a b z * (ord z : ℂ) :=
  argumentPrinciple_nullHomologous hopen hoffS hmero hord hγ hγΩ hclosed hγoff
    (hγ.isNullHomologous_of_starConvex hstar hclosed hγΩ)

/-- *The generalized residue theorem on a star-shaped open set, simple-pole regime.* Let {lean}`Ω`
be open and star-shaped about {lean}`x`, {lean}`S` finite, {lean}`f` holomorphic on
$`\Omega \setminus S`, and {lean}`γ` a closed piecewise-$`C^1` immersion in {lean}`Ω` based off
{lean}`S`, along which {lean}`f` has at worst a simple pole at each point of {lean}`S` it meets (the
other points of {lean}`S` in {lean}`Ω` may be isolated singularities of any kind, and a point of
{lean}`S` outside {lean}`Ω` has winding number $`0` and contributes nothing). Then the Cauchy
principal value of the contour integral is

$`\operatorname{p.v.}\oint_\gamma f = 2\pi i \cdot \sum_{s \in S} n_s(\gamma) \cdot \operatorname{Res}_s f`,

with the generalized, possibly non-integer, winding numbers as weights. The curve is free to pass
*through* the singularities; conditions (A′) and (B) of Hungerbühler–Wasem are automatic in this
regime, while null-homology is automatic by star-shapedness. Thus null-homology and conditions (A′)
and (B) require no additional hypotheses in this regime. -/
theorem hungerbuhlerWasem_residueTheorem_of_simple_poles_starConvex {S : Finset ℂ}
    (hstar : StarConvex ℝ x Ω) (hopen : IsOpen Ω) (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ))
    (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (hf : DifferentiableOn ℂ f (Ω \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ γ '' uIcc a b → MeromorphicAt f s)
    (h_simple : ∀ s ∈ S, s ∈ γ '' uIcc a b → ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s) :
    HasCauchyPV γ a b f
      (2 * (Real.pi : ℂ) * Complex.I * (∑ s ∈ S, windingNumber γ a b s * residue f s)) :=
  hungerbuhlerWasem_residueTheorem_of_simple_poles hopen S γ a b hγ_imm hclosed hγa hγΩ hf
    hmero (hγ_imm.isPiecewiseC1On.absolutelyContinuousOnInterval.isNullHomologous_of_starConvex
      hstar hclosed hγΩ) h_simple

/-- *The half-residue on a star-shaped open set.* An on-curve simple pole about which the immersion
has generalized winding number $`\frac{1}{2}` contributes $`\pi i \cdot \operatorname{Res}_s f` to
the principal value — the $`S = \{s\}` case of
{name}`TauCeti.Contour.hungerbuhlerWasem_residueTheorem_of_simple_poles_starConvex`. -/
theorem hasCauchyPV_half_residue_of_simple_pole_starConvex {s : ℂ} (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) (hγ_imm : IsPwC1ImmersionOn γ a b) (hclosed : γ a = γ b)
    (hγa : γ a ≠ s) (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (hf : DifferentiableOn ℂ f (Ω \ {s}))
    (hmero : s ∈ Ω → MeromorphicAt f s)
    (h_simple : s ∈ Ω → ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s)
    (hwind : windingNumber γ a b s = 1 / 2) :
    HasCauchyPV γ a b f ((Real.pi : ℂ) * Complex.I * residue f s) :=
  hasCauchyPV_half_residue_of_simple_pole hopen γ a b s hγ_imm hclosed hγa hγΩ hf hmero
    (hγ_imm.isPiecewiseC1On.absolutelyContinuousOnInterval.isNullHomologous_of_starConvex
      hstar hclosed hγΩ) h_simple hwind

/-- *The argument principle on a star-shaped open set, for a curve running through the zeros.* With
{lean}`f` analytic and non-vanishing on an open {lean}`Ω` star-shaped about {lean}`x`, off a finite
{lean}`S`, meromorphic of order {lean}`ord` at each point of {lean}`S` lying in {lean}`Ω`, and
{lean}`γ` a closed piecewise-$`C^1` immersion in {lean}`Ω` based off {lean}`S`,

$`\operatorname{p.v.}\oint_\gamma f'/f = 2\pi i \cdot \sum_{z \in S} n_z(\gamma) \cdot \operatorname{ord}(z)`.

The curve may pass through the zeros and poles of {lean}`f`; each such point contributes its order
weighted by a generalized winding number, $`\frac{1}{2}` in the standard configuration of a
positively oriented curve with a single smooth branch through the point. -/
theorem hasCauchyPV_logDeriv_starConvex {S : Finset ℂ} {ord : ℂ → ℤ} (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) (hoffS : ∀ z ∈ Ω, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ Ω → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hγ_imm : IsPwC1ImmersionOn γ a b) (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (hclosed : γ a = γ b)
    (hγa : γ a ∉ (S : Set ℂ)) :
    HasCauchyPV γ a b (logDeriv f)
      (2 * (Real.pi : ℂ) * Complex.I * ∑ z ∈ S, windingNumber γ a b z * (ord z : ℂ)) :=
  hasCauchyPV_logDeriv_nullHomologous hopen hoffS hmero hord hγ_imm hγΩ hclosed hγa
    (hγ_imm.isPiecewiseC1On.absolutelyContinuousOnInterval.isNullHomologous_of_starConvex hstar
      hclosed hγΩ)

/-- *The argument principle on a star-shaped open set, for a curve that stops and runs through the
zeros.* With {lean}`f` analytic and non-vanishing on an open {lean}`Ω` star-shaped about {lean}`x`,
off a finite {lean}`S`, meromorphic of order {lean}`ord` at each point of {lean}`S` lying in
{lean}`Ω`, and {lean}`γ` a closed piecewise-$`C^1` curve on $`[a, b]`, $`a \le b`, in {lean}`Ω`,
based off {lean}`S`, with $`\operatorname{deriv}(\gamma, t) = 0` for only finitely many
$`t \in [a, b]`, among them every point where {lean}`γ` is not differentiable, at each of which the
unit tangent $`\|\gamma'\|^{-1} \cdot \gamma'` has a limit from the right if $`t < b`, and from the
left if $`a < t`,

$`\operatorname{p.v.}\oint_\gamma f'/f = 2\pi i \cdot \sum_{z \in S} n_z(\gamma) \cdot \operatorname{ord}(z)`.

The curve may pass through the zeros and poles of {lean}`f`, and stop there. -/
theorem hasCauchyPV_logDeriv_starConvex_of_isPiecewiseC1On {S : Finset ℂ} {ord : ℂ → ℤ}
    (hstar : StarConvex ℝ x Ω) (hopen : IsOpen Ω)
    (hoffS : ∀ z ∈ Ω, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ Ω → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ Ω → meromorphicOrderAt f s = (ord s : WithTop ℤ)) (hab : a ≤ b)
    (hγ : IsPiecewiseC1On γ a b) (hZ : {t ∈ Icc a b | deriv γ t = 0}.Finite)
    (hright : ∀ t ∈ Ico a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] t) (𝓝 v))
    (hleft : ∀ t ∈ Ioc a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] t) (𝓝 v))
    (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ)) :
    HasCauchyPV γ a b (logDeriv f)
      (2 * (Real.pi : ℂ) * Complex.I * ∑ z ∈ S, windingNumber γ a b z * (ord z : ℂ)) :=
  hasCauchyPV_logDeriv_nullHomologous_of_isPiecewiseC1On hopen hoffS hmero hord hab hγ hZ hright
    hleft hγΩ hclosed hγa
    (hγ.absolutelyContinuousOnInterval.isNullHomologous_of_starConvex hstar hclosed hγΩ)

namespace Cycle

variable {C : Cycle}

/-- *Cauchy's theorem for a cycle in a star-shaped open set.* A holomorphic function integrates
to zero along every contour cycle contained in an open set star-shaped about some point. -/
theorem cauchyTheorem_starConvex (hstar : StarConvex ℝ x Ω) (hopen : IsOpen Ω) (hCΩ : IsIn C Ω)
    (hf : DifferentiableOn ℂ f Ω) :
    integral f C = 0 :=
  homologyCauchyTheorem hopen hCΩ hf (isNullHomologous_of_starConvex hstar hCΩ)

/-- *The classical residue theorem for a cycle in a star-shaped open set.* For {lean}`f` holomorphic
on $`\Omega \setminus S`, with {lean}`Ω` open and star-shaped and {lean}`S` finite, and a contour
cycle {lean}`C` in {lean}`Ω` whose trace avoids {lean}`S`,

$`\oint_C f = 2\pi i \cdot \sum_{s \in S} n_s(C) \cdot \operatorname{Res}_s f`. -/
theorem classicalResidueTheorem_starConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {S : Finset ℂ} (hstar : StarConvex ℝ x Ω)
    (hopen : IsOpen Ω) (hf : DifferentiableOn ℂ f (Ω \ (↑S : Set ℂ)))
    (hCΩ : IsIn C Ω) (hoff : ∀ s ∈ S, s ∉ trace C) :
    integral f C = (2 * (Real.pi : ℂ) * Complex.I) • ∑ s ∈ S, windingNumber s C • residue f s :=
  TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous hopen hf hCΩ hoff
    (isNullHomologous_of_starConvex hstar hCΩ)

/-- *The generalized residue theorem for a cycle in a star-shaped open set, simple-pole regime.*
Each curve of the cycle may run through the singularities, which are at worst simple poles where
they lie on the trace and isolated singularities of any kind elsewhere; the Cauchy principal value
of the cycle integral is the winding-weighted residue sum. Null-homology,
condition (A′) and condition (B) are all discharged. -/
theorem hungerbuhlerWasem_residueTheorem_of_simple_poles_starConvex {S : Finset ℂ}
    (hstar : StarConvex ℝ x Ω) (hopen : IsOpen Ω)
    (hf : DifferentiableOn ℂ f (Ω \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ trace C → MeromorphicAt f s) (hCΩ : IsIn C Ω)
    (h_imm : ∀ δ ∈ FreeAddCommGroup.support C, IsPwC1ImmersionOn (⇑δ) δ.a δ.b)
    (hbase : ∀ δ ∈ FreeAddCommGroup.support C, δ δ.a ∉ (S : Set ℂ))
    (h_simple : ∀ s ∈ S, s ∈ trace C → ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s) :
    HasCauchyPV C f
      (2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * residue f s) :=
  hungerbuhlerWasem_residueTheorem_of_simple_poles hopen S hf hmero hCΩ h_imm hbase
    (isNullHomologous_of_starConvex hstar hCΩ) h_simple

end Cycle

end TauCeti.Contour

end
