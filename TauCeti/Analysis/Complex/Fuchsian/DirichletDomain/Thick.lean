/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Basic
public import TauCeti.MeasureTheory.Group.DirichletDomain.Thick
import TauCeti.MeasureTheory.Group.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# The thick part of a cofinite Fuchsian group

Let $`\Gamma \le \operatorname{PSL}(2, \mathbb{R})` be cofinite and $`\varepsilon > 0`. The
$`\varepsilon`-thick part $`\operatorname{thickPart}(\Gamma, \varepsilon)` consists of the points of
$`\mathbb{H}` moved a hyperbolic distance at least $`\varepsilon` by every nonidentity element of
$`\Gamma`. Its intersection with any Dirichlet domain is bounded, and its image in
$`\Gamma \backslash \mathbb{H}` is compact. A point outside it is moved less than $`\varepsilon` by
some nonidentity element of $`\Gamma`, which is elliptic, parabolic, or hyperbolic of translation
length less than $`\varepsilon`.

Both statements apply the general packing argument
{name}`TauCeti.isBounded_dirichletDomain_inter_thickPart`: the hyperbolic balls of radius
$`\varepsilon / 2` all have the same positive area, because $`\operatorname{PSL}(2, \mathbb{R})`
acts transitively on $`\mathbb{H}` by isometries preserving the invariant measure, and a cofinite
group has a fundamental domain of finite area.

## Main results

* {forward}`Subgroup.IsCofinite.isBounded_dirichletDomain_inter_thickPart`: the thick part of a
  Dirichlet domain of a cofinite group is bounded.
* {forward}`Subgroup.IsCofinite.isCompact_image_thickPart`: the thick part of
  $`\Gamma \backslash \mathbb{H}` is compact.

## References

* Svetlana Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §4.1 (Dirichlet regions of cofinite groups).
* Riccardo Benedetti and Carlo Petronio, _Lectures on Hyperbolic Geometry_, Universitext,
  Springer, 1992, Chapter D (the thick part of a finite-volume hyperbolic manifold).
-/

public section

open MeasureTheory Metric MulAction TauCeti UpperHalfPlane
open _root_.UpperHalfPlane (I)

open scoped MatrixGroups

namespace Subgroup

variable {Γ : Subgroup PSL(2, ℝ)}

/-- *The thick part of a Dirichlet domain of a cofinite group is bounded.* For a cofinite
$`\Gamma \le \operatorname{PSL}(2, \mathbb{R})` and $`\varepsilon > 0`, the points of a Dirichlet
domain moved a hyperbolic distance at least {lean}`ε` by every nonidentity element of {lean}`Γ` form
a bounded set. -/
theorem IsCofinite.isBounded_dirichletDomain_inter_thickPart (hΓ : Γ.IsCofinite) (p : ℍ)
    {ε : ℝ} (hε : 0 < ε) : Bornology.IsBounded (dirichletDomain Γ p ∩ thickPart Γ ε) := by
  have := hΓ.discreteTopology
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain Γ
  exact TauCeti.isBounded_dirichletDomain_inter_thickPart hs (hΓ.volume_ne_top hs)
    (measure_ball_pos volume p (half_pos hε)).ne'
    (fun z ↦ (measure_ball_eq_measure_ball (G := PSL(2, ℝ)) volume z p _).ge) p

/-- *The thick part of the quotient of a cofinite group is compact.* For a cofinite
$`\Gamma \le \operatorname{PSL}(2, \mathbb{R})` and $`\varepsilon > 0`, the image in
$`\Gamma \backslash \mathbb{H}` of the points moved a hyperbolic distance at least {lean}`ε` by
every nonidentity element of {lean}`Γ` is compact. -/
theorem IsCofinite.isCompact_image_thickPart (hΓ : Γ.IsCofinite) {ε : ℝ} (hε : 0 < ε) :
    IsCompact (Quotient.mk (orbitRel Γ ℍ) '' thickPart Γ ε) := by
  have := hΓ.discreteTopology
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain Γ
  exact TauCeti.isCompact_image_thickPart hs (hΓ.volume_ne_top hs)
    (measure_ball_pos volume I (half_pos hε)).ne'
    fun z ↦ (measure_ball_eq_measure_ball (G := PSL(2, ℝ)) volume z I _).ge

end Subgroup
