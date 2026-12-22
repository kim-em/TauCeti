/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Reduction
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of the reduction

Every reduced closed subgroup of $`G_K` is contained in the base change $`(G_{\mathrm{red}})_K` of
the reduction $`G_{\mathrm{red}}` of an affine group $`G` along $`k \to K`: a nilpotent function on
$`G` stays nilpotent on $`G_K`, so it vanishes on every reduced closed subgroup. In terms of Hopf
ideals, the base change of the ideal of $`G_{\mathrm{red}}` lies in the ideal of every such
subgroup. This is the base-changed form of
{name}`TauCeti.HopfIdeal.reduction_le_of_isReduced_quotient`.

## Main declarations

* {forward}`TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_reduction_le_of_isReduced_quotient`: the base
  change of the reduction lies in every Hopf ideal of $`K \otimes_{k} H` with reduced quotient.
-/

public section

open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {k : Type u} {K : Type w} [CommRing k] [IsReduced k] [CommRing K] [Algebra k K]
variable {H : _root_.CommHopfAlgCat.{v} k} [IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))]

/-- The base change of the reduction of {lean}`H` is contained in every Hopf ideal of
$`K \otimes_{k} H` whose quotient is reduced. -/
theorem baseChangeHopfIdeal_reduction_le_of_isReduced_quotient
    (J : HopfIdeal K (baseChange (K := K) H)) [IsReduced ((K ⊗[k] H) ⧸ J.toIdeal)] :
    baseChangeHopfIdeal (K := K) (HopfIdeal.reduction k H) ≤ J := by
  rw [← HopfIdeal.toIdeal_le_toIdeal, baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap,
    HopfIdeal.reduction_toIdeal, nilradical]
  -- The preimage of the radical ideal `J` is radical, so it contains the nilradical.
  exact (((Ideal.isRadical_iff_quotient_reduced J.toIdeal).mpr inferInstance).comap
    _).radical_le_iff.mpr bot_le

end TauCeti.CommHopfAlgCat
