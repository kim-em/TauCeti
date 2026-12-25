/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl vector in root dominance

Let $`\rho` be the Weyl vector of a base of a root pairing with finitely many roots, and $`w` an
element of the Weyl group. Then $`w \rho - \rho = -\sum_{\alpha > 0, w^{-1} \alpha < 0} \alpha`
({name}`TauCeti.smul_weylVector_sub_weylVector`), so both

* $`\rho - w \rho = \sum_{\alpha > 0, w^{-1} \alpha < 0} \alpha` and
* $`\rho + w \rho = 2\rho - (\rho - w \rho) = \sum_{\alpha > 0, w^{-1} \alpha > 0} \alpha`

are sums of positive roots. In integral root dominance ({name}`RootPairing.rootLE`) this says that
$`w \rho \le \rho` and $`-(w \rho) \le \rho`: the Weyl vector dominates its whole Weyl orbit and the
negated orbit. These are the root-cone comparisons by which the regions of slopes excluded by the
two classicality criteria of higher Coleman theory are compared.

## Main results

* {forward}`TauCeti.rootLE_smul_weylVector`: $`w \rho \le \rho`.
* {forward}`TauCeti.rootLE_neg_smul_weylVector`: $`-(w \rho) \le \rho`.

## References

* G. Boxer and V. Pilloni, _Higher Coleman theory_, §5.11.
-/

public section

namespace TauCeti

open RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] [CharZero R] [Invertible (2 : R)]
  (b : P.Base)

/-- *The Weyl vector dominates its Weyl orbit*: $`\rho - w \rho` is the sum of the positive roots
that $`w^{-1}` makes negative. -/
theorem rootLE_smul_weylVector (w : P.weylGroup) :
    P.rootLE b (w • weylVector P b) (weylVector P b) := by
  rw [rootLE_iff_sub_mem_posRootCone, ← neg_sub, smul_weylVector_sub_weylVector, neg_neg]
  exact sum_root_mem_posRootCone_of_subset P b (inversionsFinset_subset_posRootsFinset P b _)

/-- *The Weyl vector dominates its negated Weyl orbit*: $`\rho + w \rho` is the sum of the positive
roots that $`w^{-1}` keeps positive. -/
theorem rootLE_neg_smul_weylVector (w : P.weylGroup) :
    P.rootLE b (-(w • weylVector P b)) (weylVector P b) := by
  classical
  have h : weylVector P b - -(w • weylVector P b) =
      ∑ i ∈ posRootsFinset P b \ inversionsFinset P b w⁻¹, P.root i := by
    rw [Finset.sum_sdiff_eq_sub (inversionsFinset_subset_posRootsFinset P b _),
      ← twoWeylVector_def, ← two_smul_weylVector, ← neg_neg (∑ i ∈ _, P.root i),
      ← smul_weylVector_sub_weylVector]
    -- `module` would read the Weyl-group scalar as a coefficient, so the translate is made an atom
    generalize w • weylVector P b = a
    module
  rw [rootLE_iff_sub_mem_posRootCone, h]
  exact sum_root_mem_posRootCone_of_subset P b Finset.sdiff_subset

end TauCeti
