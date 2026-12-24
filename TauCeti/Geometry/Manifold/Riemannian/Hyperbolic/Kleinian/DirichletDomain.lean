/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Kleinian.Covolume
public import TauCeti.MeasureTheory.Group.DirichletDomain.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Equidistant
import TauCeti.Topology.MetricSpace.IsometricSMul
import scripts.DocRoles

set_option doc.verso true

/-!
# Dirichlet domains of Kleinian groups

Let $`\Gamma \le \operatorname{PSL}(2, \mathbb{C})` be a discrete subgroup and let $`p_0` be a point
of hyperbolic three-space $`\mathbb{H}^3 = \operatorname{UpperHalfSpace}(\mathbb{C})` with trivial
stabilizer in $`\Gamma`. The Dirichlet domain $`\operatorname{dirichletDomain}(\Gamma, p_0)` is the
set of points of $`\mathbb{H}^3` at least as close to $`p_0` as to every point $`g \cdot p_0` of its
orbit. It is a measurable fundamental domain for the action of $`\Gamma` on $`\mathbb{H}^3` with its
hyperbolic volume.

This is the generic theorem {name}`TauCeti.isFundamentalDomain_dirichletDomain` for this action. The
action is isometric, $`\mathbb{H}^3` is a proper metric space, a discrete subgroup acts properly
discontinuously ({name}`TauCeti.UpperHalfSpace.properlyDiscontinuousSMul_of_discrete`), and the
equidistant set of two distinct points is null
({name}`TauCeti.UpperHalfSpace.volume_setOfPred_dist_eq_dist`). Points with trivial stabilizer exist
({name}`TauCeti.UpperHalfSpace.freeLocus_nonempty`), so every discrete subgroup has a Dirichlet
fundamental domain.

The file follows its $`\operatorname{PSL}(2, \mathbb{R})` counterpart for Fuchsian groups,
{module -checked}`TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Basic`.

## Main statements

* {forward}`Subgroup.isFundamentalDomain_dirichletDomain_kleinian`: the Dirichlet domain of a
  discrete subgroup at a point with trivial stabilizer is a fundamental domain.
* {forward}`Subgroup.exists_isFundamentalDomain_dirichletDomain_kleinian`: every discrete subgroup
  of $`\operatorname{PSL}(2, \mathbb{C})` has a Dirichlet domain that is a fundamental domain.

## References

* Ratcliffe, _Foundations of Hyperbolic Manifolds_, GTM 149, for fundamental polyhedra and
  Dirichlet domains.
-/

public section

open MeasureTheory MulAction TauCeti

open scoped MatrixGroups

namespace TauCeti.UpperHalfSpace

variable (Γ : Subgroup PSL(2, ℂ)) [DiscreteTopology Γ]

/-- *Dirichlet domains of Kleinian groups are fundamental domains.* For a discrete subgroup
$`\Gamma \le \operatorname{PSL}(2, \mathbb{C})`, the Dirichlet domain centred at a point of
$`\mathbb{H}^3` with trivial stabilizer is a measurable fundamental domain for the action of
{lean}`Γ` on $`\mathbb{H}^3`. -/
theorem _root_.Subgroup.isFundamentalDomain_dirichletDomain_kleinian {p₀ : UpperHalfSpace ℂ}
    (hp₀ : p₀ ∈ (freeLocus Γ (UpperHalfSpace ℂ) : Set (UpperHalfSpace ℂ))) :
    IsFundamentalDomain Γ (dirichletDomain Γ p₀) volume :=
  TauCeti.isFundamentalDomain_dirichletDomain volume ((mem_freeLocus Γ _).mp hp₀)
    fun _ _ ↦ volume_setOfPred_dist_eq_dist

/-- Every discrete subgroup of $`\operatorname{PSL}(2, \mathbb{C})` has a Dirichlet domain in
$`\mathbb{H}^3` that is a measurable fundamental domain for the action of {lean}`Γ` on
$`\mathbb{H}^3`: there is a centre $`p_0` such that $`\operatorname{dirichletDomain}(\Gamma, p_0)`
is a fundamental domain. -/
theorem _root_.Subgroup.exists_isFundamentalDomain_dirichletDomain_kleinian :
    ∃ p₀ : UpperHalfSpace ℂ, IsFundamentalDomain Γ (dirichletDomain Γ p₀) volume :=
  let ⟨p₀, hp₀⟩ := freeLocus_nonempty Γ
  ⟨p₀, Γ.isFundamentalDomain_dirichletDomain_kleinian hp₀⟩

end TauCeti.UpperHalfSpace
