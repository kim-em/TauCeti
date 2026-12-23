/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Covolume
public import TauCeti.Analysis.Complex.UpperHalfPlane.DirichletDomain.Faces
public import TauCeti.Topology.MetricSpace.IsometricSMul
import TauCeti.MeasureTheory.Group.DirichletDomain.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Dirichlet domains of Fuchsian groups

Let $`\Gamma \le \operatorname{PSL}(2, \mathbb{R})` be discrete and let $`p \in \mathbb{H}` have
trivial stabilizer in $`\Gamma`. The Dirichlet domain $`\operatorname{dirichletDomain}(\Gamma, p)`
consists of the points of $`\mathbb{H}` hyperbolically at least as close to $`p` as to every other
point of the orbit $`\Gamma \cdot p`. It is a closed measurable fundamental domain for $`\Gamma`:
its translates cover $`\mathbb{H}`, and two distinct translates meet only along a hyperbolic
perpendicular bisector, which has zero area. In particular the covolume of $`\Gamma` is the
hyperbolic area of any Dirichlet domain centred at a point with trivial stabilizer, and every
discrete subgroup has such a Dirichlet domain, since points with trivial stabilizer exist.

The Dirichlet domain is the starting point of the Dirichlet polygon: for a cofinite group it is a
finite-sided convex hyperbolic polygon whose sides are paired by elements of $`\Gamma`. Its geodesic
convexity and closed-half-plane description are supplied by
{name}`TauCeti.UpperHalfPlane.geodesicSegment_subset_dirichletDomain` and
{name}`TauCeti.UpperHalfPlane.dirichletDomain_eq_iInter_closure_leftHalfPlane`.

The imported {name}`TauCeti.dirichletFace` API describes its equality faces: these cover the
boundary, form a locally finite family, and the face indexed by $`g` is paired with that indexed by
$`g^{-1}` by the transformation $`g^{-1}`. Nontrivial faces are geodesically convex boundary pieces,
and nonempty bounded faces are geodesic segments. Global finite-sidedness and the construction of
ideal vertices require further polygon geometry.

## Main results

* {forward}`Subgroup.isFundamentalDomain_dirichletDomain`: a Dirichlet domain centred at a point
  with trivial stabilizer is a fundamental domain.
* {forward}`Subgroup.exists_isFundamentalDomain_dirichletDomain`: every discrete subgroup has a
  Dirichlet fundamental domain.

## References

* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91,
  Springer, 1983, §9.4.
* Svetlana Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, Theorem 3.2.2.
-/

public section

open MeasureTheory MulAction TauCeti UpperHalfPlane

open scoped MatrixGroups UpperHalfPlane

namespace Subgroup

variable (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]

/-- *Dirichlet domains are fundamental domains.* For a discrete subgroup
$`\Gamma \le \operatorname{PSL}(2, \mathbb{R})`, the Dirichlet domain centred at a point of
$`\mathbb{H}` with trivial stabilizer is a measurable fundamental domain for the action of {lean}`Γ`
on $`\mathbb{H}`. -/
theorem isFundamentalDomain_dirichletDomain {p : ℍ} (hp : p ∈ freeLocus Γ ℍ) :
    IsFundamentalDomain Γ (dirichletDomain Γ p) :=
  TauCeti.isFundamentalDomain_dirichletDomain volume ((mem_freeLocus Γ ℍ).mp hp)
    fun _ _ ↦ UpperHalfPlane.volume_setOf_dist_eq_dist

/-- Every discrete subgroup of $`\operatorname{PSL}(2, \mathbb{R})` has a Dirichlet domain which is
a fundamental domain. -/
theorem exists_isFundamentalDomain_dirichletDomain :
    ∃ p : ℍ, IsFundamentalDomain Γ (dirichletDomain Γ p) :=
  let ⟨p, hp⟩ := freeLocus_nonempty Γ
  ⟨p, isFundamentalDomain_dirichletDomain Γ hp⟩

variable {Γ}

/-- A discrete subgroup with compact coarse quotient is cofinite. Its compact Dirichlet
fundamental domain has finite hyperbolic area. -/
theorem isCofinite_of_compactSpace [CompactSpace (orbitRel.Quotient Γ ℍ)] : Γ.IsCofinite := by
  obtain ⟨p, hp⟩ := Γ.exists_isFundamentalDomain_dirichletDomain
  exact hp.isCofinite_of_volume_ne_top (isCompact_dirichletDomain_of_compactSpace p).measure_ne_top

end Subgroup
