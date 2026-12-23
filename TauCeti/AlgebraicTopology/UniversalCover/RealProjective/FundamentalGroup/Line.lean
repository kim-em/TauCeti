/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
public import TauCeti.AlgebraicTopology.NotSimplyConnected
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Circle
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental group of the real projective line is $`\mathbb{Z}`

For $`n = 1`, real projective space $`\mathrm{RP}^1` is homeomorphic to the circle {name}`Circle`
via {name}`TauCeti.RealProjectiveSpace.Line.homeomorphCircle`.

Transporting the circle computation
$`\pi_1(\mathrm{Circle}, z) \simeq_{*} \operatorname{Multiplicative}(\mathbb{Z})`
({name}`Circle.fundamentalGroupMulEquiv`) across $`\mathrm{RP}^1 \simeq_{t} \mathrm{Circle}` gives

  $`\pi_1(\mathrm{RP}^1, x) \simeq_{*} \operatorname{Multiplicative}(\mathbb{Z})`

at any basepoint {forward_lean (ns := TauCeti)}`(x : RealProjectiveSpace 1)`.

For $`2 \le n`, the fundamental group computation is developed in the sibling module
{module -checked}`TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic`,
yielding $`\pi_1(\mathrm{RP}^n) \simeq_{*} \mathbb{Z}^\times`.

## Main declarations

* {forward}`TauCeti.RealProjectiveSpace.Line.fundamentalGroupMulEquiv`:
  $`\pi_1(\mathrm{RP}^1, x) \simeq_{*} \operatorname{Multiplicative}(\mathbb{Z})` at any basepoint.
* {forward}`TauCeti.RealProjectiveSpace.Line.nontrivial_fundamentalGroup`:
  $`\pi_1(\mathrm{RP}^1, x)` is nontrivial.
* {forward}`TauCeti.RealProjectiveSpace.Line.infinite_fundamentalGroup`: $`\pi_1(\mathrm{RP}^1, x)`
  is infinite.
* {forward}`TauCeti.RealProjectiveSpace.Line.card_fundamentalGroup`:
  {forward_lean (ns := TauCeti)}`Nat.card (FundamentalGroup (RealProjectiveSpace 1) x) = 0`,
  expressing infinitude under the {name}`Nat.card` convention.
* {forward}`TauCeti.RealProjectiveSpace.Line.not_simplyConnectedSpace`: $`\mathrm{RP}^1` is not
  simply connected.
* {forward}`TauCeti.RealProjectiveSpace.Line.not_contractibleSpace`: $`\mathrm{RP}^1` is not
  contractible.
-/

public section

namespace TauCeti

namespace RealProjectiveSpace

namespace Line

noncomputable section

/-- *The fundamental group of the real projective line is infinite cyclic.* The isomorphism is
obtained by transporting the complex-circle computation across {name}`homeomorphCircle`. -/
def fundamentalGroupMulEquiv (x : RealProjectiveSpace 1) :
    FundamentalGroup (RealProjectiveSpace 1) x ≃* Multiplicative ℤ :=
  (FundamentalGroup.homeomorphMulEquiv homeomorphCircle x).trans
    (homeomorphCircle x).fundamentalGroupMulEquiv

/-- {name}`fundamentalGroupMulEquiv` factors as transport along
$`\operatorname{homeomorphCircle} : \mathrm{RP}^1 \simeq_{t} \mathrm{Circle}`, followed by the
circle fundamental-group computation {name}`Circle.fundamentalGroupMulEquiv` at the image basepoint.
-/
theorem fundamentalGroupMulEquiv_def (x : RealProjectiveSpace 1) :
    fundamentalGroupMulEquiv x =
      (FundamentalGroup.homeomorphMulEquiv homeomorphCircle x).trans
        (homeomorphCircle x).fundamentalGroupMulEquiv :=
  (rfl)

/-- The fundamental group of $`\mathrm{RP}^1` at any basepoint is nontrivial. -/
theorem nontrivial_fundamentalGroup (x : RealProjectiveSpace 1) :
    Nontrivial (FundamentalGroup (RealProjectiveSpace 1) x) :=
  (fundamentalGroupMulEquiv x).toEquiv.nontrivial

/-- The fundamental group of $`\mathrm{RP}^1` at any basepoint is infinite. -/
theorem infinite_fundamentalGroup (x : RealProjectiveSpace 1) :
    Infinite (FundamentalGroup (RealProjectiveSpace 1) x) :=
  Infinite.of_injective _ (fundamentalGroupMulEquiv x).symm.injective

/-- The fundamental group of $`\mathrm{RP}^1` has {name}`Nat.card` zero because it is infinite. -/
@[simp]
theorem card_fundamentalGroup (x : RealProjectiveSpace 1) :
    Nat.card (FundamentalGroup (RealProjectiveSpace 1) x) = 0 := by
  let := infinite_fundamentalGroup x
  exact Nat.card_eq_zero_of_infinite

/-- The real projective line is not simply connected. -/
theorem not_simplyConnectedSpace : ¬ SimplyConnectedSpace (RealProjectiveSpace 1) :=
  haveI := nontrivial_fundamentalGroup basepoint
  not_simplyConnectedSpace_of_nontrivial_fundamentalGroup basepoint

/-- The real projective line is not contractible. -/
theorem not_contractibleSpace : ¬ ContractibleSpace (RealProjectiveSpace 1) :=
  not_contractibleSpace_of_not_simplyConnectedSpace not_simplyConnectedSpace

end
end Line
end RealProjectiveSpace
end TauCeti
