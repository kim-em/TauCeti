/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Basic
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Grassmannian.SphereBundle.SpecialUnitary
public import TauCeti.Topology.Homotopy.SerreFibration.TotalSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex special unitary groups are simply connected

For every finite index type $`\iota`, the complex special unitary group $`\operatorname{SU}(\iota)`
is simply connected ({forward}`Matrix.instSimplyConnectedSpaceSpecialUnitaryGroupComplex`).

The proof is the classical induction on the size along the sphere bundles
$`\operatorname{SU}(n) \to \operatorname{SU}(1 + n) \to S^{2n+1}`, $`A \mapsto A e_0`
({name}`TauCeti.specialUnitarySphereMap`). For $`n \ge 1` this evaluation map is locally trivial
with fibre $`\operatorname{SU}(n)` ({name}`TauCeti.exists_trivialization_specialUnitarySphereMap`),
and its base, the unit sphere $`S^{2n+1}` of $`\mathbb{C}^{1 + n}`, sits in a real vector space of
dimension $`2n + 2 > 2`, so it is simply connected
({name}`TauCeti.simplyConnectedSpace_sphere_euclideanSpace_complex`). The total space of a locally
trivial map with simply connected base and fibre is simply connected
({name}`TauCeti.simplyConnectedSpace_of_exists_trivialization`), which carries the induction from
$`\operatorname{SU}(n)` to $`\operatorname{SU}(1 + n)`. It starts from $`\operatorname{SU}(0)` and
$`\operatorname{SU}(1)`, which are points. A general finite index type is reduced to
{lean}`fun (ι : Type) [Fintype ι] => Fin (Fintype.card ι)` by reindexing rows and columns
({name}`Matrix.specialUnitaryReindexContinuousMulEquiv`).

For $`\operatorname{SU}(2)` this recovers
{name (scope := "TauCeti.Topology.Algebra.Quaternion.Unitary")}`Matrix.instSimplyConnectedSpaceSpecialUnitaryGroupFinTwoComplex`,
proved without the fibration from the unit quaternions, a three-sphere. Over $`\mathbb{R}` the
analogous statement is false: $`\operatorname{SO}(n)` is not simply connected for $`n \ge 2`
({name (scope := "TauCeti.Topology.Algebra.CliffordAlgebra.Spin.UniversalCover")}`TauCeti.not_simplyConnectedSpace_specialOrthogonalGroup`).

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §4.2 (the fibre bundles
  $`\operatorname{SU}(n) \to \operatorname{SU}(n + 1) \to S^{2n+1}` and the long exact sequence of
  homotopy groups).
-/

public section

open Metric

namespace Matrix

/-- $`\operatorname{SU}(n)` is simply connected for every {lean}`n`, by induction along the sphere
bundles $`\operatorname{SU}(n) \to \operatorname{SU}(1 + n) \to S^{2n+1}`. -/
private theorem simplyConnectedSpace_specialUnitaryGroup_fin :
    ∀ n : ℕ, SimplyConnectedSpace (specialUnitaryGroup (Fin n) ℂ)
  | 0 => SimplyConnectedSpace.ofContractible _
  | 1 => SimplyConnectedSpace.ofContractible _
  | n + 2 => by
    have := simplyConnectedSpace_specialUnitaryGroup_fin (n + 1)
    have := TauCeti.simplyConnectedSpace_sphere_euclideanSpace_complex (k := n + 1) (by omega)
    rw [show n + 1 + 1 = 1 + (n + 1) by omega] at this
    have h : SimplyConnectedSpace (specialUnitaryGroup (Fin (1 + (n + 1))) ℂ) :=
      TauCeti.simplyConnectedSpace_of_exists_trivialization
        (TauCeti.exists_trivialization_specialUnitarySphereMap (𝕜 := ℂ) (n := n + 1))
    rwa [show 1 + (n + 1) = n + 2 by omega] at h

/-- *The complex special unitary group $`\operatorname{SU}(\iota)` is simply connected*, for every
finite index type {lean}`ι`. -/
instance instSimplyConnectedSpaceSpecialUnitaryGroupComplex {ι : Type*} [Fintype ι]
    [DecidableEq ι] : SimplyConnectedSpace (specialUnitaryGroup ι ℂ) := by
  have := simplyConnectedSpace_specialUnitaryGroup_fin (Fintype.card ι)
  exact (specialUnitaryReindexContinuousMulEquiv ℂ (Fintype.equivFin ι)).toHomeomorph
    |>.toHomotopyEquiv.simplyConnectedSpace

end Matrix
