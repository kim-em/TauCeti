/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.Puncture.Connected
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Monodromy.MappingClassAction
import scripts.DocRoles

set_option doc.verso true

/-!
# The outer action of the mapping class group of a punctured surface

A punctured surface $`S = \Sigma \setminus P` is path-connected
({name}`TauCeti.PuncturedSurface.pathConnectedSpace_carrier`), so for every $`x \in S` the outer
action $`\Psi_x` of ambient mapping classes on $`\pi_1(S, x)` restricts to the
orientation-preserving mapping classes $`\operatorname{Mod}_{g,n}` of $`S`
({forward}`TauCeti.PuncturedSurface.outerAction`). A class with representative $`f` acts by the
outer class of $`f_{\delta}` for any path $`\delta` from $`x` to $`f(x)`, and changing the basepoint
along a path carries $`\Psi_x` to $`\Psi_{x'}`.

This is the outer action through which $`\operatorname{Mod}_{g,n}` acts on representation classes,
by $`[f] \cdot [\rho] = [\rho \circ \Psi_x[f]^{-1}]`, and on finite connected covers of $`S` by
postcomposition of the covering projection: the monodromy class of $`f \circ p` is
$`\Psi_x[f] \cdot [\rho_p]` ({forward}`TauCeti.PuncturedSurface.monodromyClass_smul`).

## Main declarations

* {forward}`TauCeti.PuncturedSurface.outerAction`: $`\Psi_x`, a monoid homomorphism from
  $`\operatorname{Mod}_{g,n}` to $`\operatorname{Out}(\pi_1(S, x))`.
* {forward}`TauCeti.PuncturedSurface.outerAction_mk`: a representative acts by its induced outer
  automorphism along any path.
* {forward}`TauCeti.PuncturedSurface.outerAutMulEquivOfPath_outerAction`: compatibility with change
  of basepoint.
* {forward}`TauCeti.PuncturedSurface.coe_smul_eq_outerAction_smul` and
  {forward}`TauCeti.PuncturedSurface.monodromyClass_smul`: $`\operatorname{Mod}_{g,n}` acts on
  representation classes and, through monodromy, on finite connected covers by $`\Psi_x`.
-/

public section

open Topology
open scoped Manifold

namespace TauCeti.PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (S : PuncturedSurface X)

/-- *The outer action of $`\operatorname{Mod}_{g,n}`*, $`\Psi_x`, a monoid homomorphism from
$`\operatorname{Mod}_{g,n}` to $`\operatorname{Out}(\pi_1(S, x))`: the outer action of ambient
mapping classes of the punctured surface, through ordinary isotopy classes, restricted to the
orientation-preserving classes. -/
noncomputable def outerAction (x : S.carrier) :
    S.orientationPreservingCarrierMappingClasses →* OuterAut (FundamentalGroup S.carrier x) :=
  (mappingClassOuterAction x).comp
    ((AmbientMappingClassGroup.toMappingClassGroupFull S.carrier).comp
      S.orientationPreservingCarrierMappingClasses.subtype)

/-- $`\Psi_x` on $`\operatorname{Mod}_{g,n}` is the outer action of the underlying ambient mapping
class. -/
theorem outerAction_apply (x : S.carrier) (a : S.orientationPreservingCarrierMappingClasses) :
    S.outerAction x a =
      mappingClassOuterAction x
        (AmbientMappingClassGroup.toMappingClassGroupFull S.carrier (a : _)) :=
  (rfl)

/-- A representative homeomorphism {lean}`f` acts by the outer class of $`f_{\delta}`, for any path
{lean}`δ` from the basepoint to its image. -/
theorem outerAction_mk (x : S.carrier) (f : S.carrier ≃ₜ S.carrier)
    (hf : (QuotientGroup.mk f : AmbientMappingClassGroup S.carrier) ∈
      S.orientationPreservingCarrierMappingClasses) (δ : Path x (f x)) :
    S.outerAction x ⟨QuotientGroup.mk f, hf⟩ = OuterAut.mk (f.homeomorphMulAutOfPath δ) := by
  rw [outerAction_apply, AmbientMappingClassGroup.toMappingClassGroupFull_mk,
    f.mappingClassOuterAction_mk δ]

/-- *Change of basepoint.* The path-independent isomorphism
$`\operatorname{Out}(\pi_1(S, x)) \simeq_{*} \operatorname{Out}(\pi_1(S, x'))` induced by a path
from {lean}`x` to {lean}`x'` carries $`\Psi_x` to $`\Psi_{x'}`. -/
theorem outerAutMulEquivOfPath_outerAction {x x' : S.carrier} (σ : Path x x')
    (a : S.orientationPreservingCarrierMappingClasses) :
    σ.outerAutMulEquivOfPath (S.outerAction x a) = S.outerAction x' a :=
  σ.outerAutMulEquivOfPath_mappingClassOuterAction _

/-- $`\operatorname{Mod}_{g,n}` acts on conjugacy classes of representations of $`\pi_1(S, x)`
through $`\Psi_x`, $`[f] \cdot [\rho] = [\rho \circ \Psi_x[f]^{-1}]`. -/
theorem coe_smul_eq_outerAction_smul {x : S.carrier} {K : Type*} [Group K]
    (a : S.orientationPreservingCarrierMappingClasses)
    (c : MonoidHom.ConjugacyClass (FundamentalGroup S.carrier x) K) :
    (a : AmbientMappingClassGroup S.carrier) • c = S.outerAction x a • c := by
  rw [ambientMappingClassGroup_smul_def, mappingClassGroupFull_smul_def, outerAction_apply]

/-- *$`\operatorname{Mod}_{g,n}` acts on finite covers through $`\Psi_x`.* The monodromy class of
the cover obtained by postcomposing the covering projection with a class of
$`\operatorname{Mod}_{g,n}` is the image of the monodromy class of the cover under $`\Psi_x` of that
class. -/
theorem monodromyClass_smul {x : S.carrier} {n : ℕ}
    (a : S.orientationPreservingCarrierMappingClasses)
    (C : ConnectedCoverClass (X := TopCat.of S.carrier) x n) :
    ((a : AmbientMappingClassGroup S.carrier) • C).monodromyClass =
      S.outerAction x a • C.monodromyClass :=
  (ConnectedCoverClass.monodromyClass_ambientMappingClassGroup_smul _ C).trans
    (S.coe_smul_eq_outerAction_smul a _)

end TauCeti.PuncturedSurface
