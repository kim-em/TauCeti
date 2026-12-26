/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv
public import TauCeti.Topology.PathSpace.Moore.Replacement.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# The base change of the Moore-path replacement of the identity

For the identity of $`B`, the Moore-path replacement is the space of Moore paths in $`B` with their
end point. Its base change along a map $`g : B' \to B`, the space of pairs $`(y, (e, \gamma))` of a
point $`y \in B'` and a Moore path $`\gamma` from $`e` to $`g(y)`, retracts onto $`B'` up to
homotopy: the projection to $`B'` is a homotopy equivalence, with homotopy inverse
$`y \mapsto (y, (g(y), \operatorname{const}))`
({forward}`TauCeti.MooreReplacement.pullbackIdHomotopyEquiv`). It is the base change along $`g`
({name}`TauCeti.FiberHomotopyEquiv.pullback`) of the fibre homotopy equivalence between the Hurewicz
fibration {name}`id` and its replacement ({name}`TauCeti.MooreReplacement.fiberHomotopyEquiv`),
followed by the identification of the base change of {name}`id` along $`g` with $`B'`. Moving the
point $`e` along $`\gamma` joins the map $`(y, (e, \gamma)) \mapsto e` to $`g` after the projection
({forward}`TauCeti.MooreReplacement.homotopic_proj_comp_pullbackSnd`).

## Main definitions

* {forward}`TauCeti.MooreReplacement.pullbackIdHomotopyEquiv`: the projection from the base change
  along $`g : B' \to B` of the Moore-path replacement of the identity of $`B` to $`B'`, as a
  homotopy equivalence.

## Main results

* {forward}`TauCeti.MooreReplacement.homotopic_proj_comp_pullbackSnd`: on the base change along
  $`g`, $`(y, (e, \gamma)) \mapsto e` is homotopic to $`(y, (e, \gamma)) \mapsto g y`.

## References

* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter I.7.
-/

public section

noncomputable section

namespace TauCeti.MooreReplacement

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']

/-- *On the base change of the replacement of the identity, $`e` is homotopic to $`g(y)`*: on the
base change along {lean}`g` of the Moore-path replacement of the identity of {lean}`B`, moving $`e`
along $`\gamma` joins $`(y, (e, \gamma)) \mapsto e` to $`(y, (e, \gamma)) \mapsto g y`. -/
theorem homotopic_proj_comp_pullbackSnd (g : C(B', B)) :
    ((proj (.id B)).comp (ContinuousMap.pullbackSnd ⇑g ⇑(endpoint (.id B)))).Homotopic
      (g.comp (ContinuousMap.pullbackFst ⇑g ⇑(endpoint (.id B)))) := by
  have h := (homotopic_comp_proj_endpoint (.id B)).comp
    (ContinuousMap.Homotopic.refl (ContinuousMap.pullbackSnd ⇑g ⇑(endpoint (.id B))))
  -- the end point of `γ` is `g y`
  have hsq : (endpoint (.id B)).comp (ContinuousMap.pullbackSnd ⇑g ⇑(endpoint (.id B))) =
      g.comp (ContinuousMap.pullbackFst ⇑g ⇑(endpoint (.id B))) :=
    ContinuousMap.ext fun z ↦ by simp
  rwa [ContinuousMap.id_comp, hsq] at h

/-- *The base change of the Moore-path replacement of the identity retracts onto the base*: for
$`g : B' \to B`, the projection from the space of pairs $`(y, (e, \gamma))` of a point $`y \in B'`
and a Moore path $`\gamma` from $`e` to $`g(y)` onto {lean}`B'` is a homotopy equivalence, with
homotopy inverse $`y \mapsto (y, (g(y), \operatorname{const}))`. It is the base change along
{lean}`g` of the fibre homotopy equivalence between {name}`id` and its replacement. -/
def pullbackIdHomotopyEquiv (g : C(B', B)) :
    ContinuousMap.HomotopyEquiv (MooreReplacementPullback (.id B) g) B' :=
  -- `isHurewiczFibration_id` is about `id`, the coercion of `ContinuousMap.id B`
  .trans ((fiberHomotopyEquiv (p := .id B)
      (ContinuousMap.coe_id B ▸ isHurewiczFibration_id)).symm.pullback ⇑g).toHomotopyEquiv
    (Homeomorph.pullbackId g).toHomotopyEquiv

/-- The homotopy equivalence {name}`TauCeti.MooreReplacement.pullbackIdHomotopyEquiv` is the
projection $`(y, (e, \gamma)) \mapsto y`. -/
@[simp]
theorem pullbackIdHomotopyEquiv_apply (g : C(B', B))
    (z : MooreReplacementPullback (.id B) g) :
    pullbackIdHomotopyEquiv g z = z.val.1 := by
  simp only [pullbackIdHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans_apply,
    Homeomorph.coe_toHomotopyEquiv, FiberHomotopyEquiv.toHomotopyEquiv_apply,
    Homeomorph.pullbackId_apply, FiberHomotopyEquiv.coe_pullback_toFun_apply]

/-- The homotopy inverse of {name}`TauCeti.MooreReplacement.pullbackIdHomotopyEquiv` sends {lean}`y`
to the constant path at {lean}`g y`. -/
@[simp]
theorem coe_pullbackIdHomotopyEquiv_symm_apply (g : C(B', B)) (y : B') :
    ((pullbackIdHomotopyEquiv g).symm y : B' × MooreReplacement (.id B)) =
      (y, incl (.id B) (g y)) := by
  simp only [pullbackIdHomotopyEquiv, ContinuousMap.HomotopyEquiv.symm_trans,
    ContinuousMap.HomotopyEquiv.trans_apply, ← Homeomorph.symm_toHomotopyEquiv,
    Homeomorph.coe_toHomotopyEquiv, FiberHomotopyEquiv.toHomotopyEquiv_symm_apply,
    FiberHomotopyEquiv.coe_pullback_invFun_apply, FiberHomotopyEquiv.symm_invFun,
    fiberHomotopyEquiv_toFun, Homeomorph.coe_pullbackId_symm_apply]

end TauCeti.MooreReplacement
