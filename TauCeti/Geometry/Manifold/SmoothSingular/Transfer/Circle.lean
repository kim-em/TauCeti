/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.Circle
public import TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Obstruction
import scripts.DocRoles

set_option doc.verso true

/-!
# Obstruction to point-retract smooth-chain transfer on the circle

Combining {name}`TauCeti.homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero` (from
{module}`TauCeti.Geometry.Manifold.SmoothSingular.Circle`) with the general obstruction in
{module}`TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Obstruction` shows that for integral
singular chains ({lean}`ModuleCat.of ℤ ℤ`), the point-retract candidate $`r_* \gg s \gg j_*`
factoring through {name}`PUnit` cannot serve as either a left or right homotopy inverse of the
smooth-chain inclusion on {name}`Circle` without the homotopy $`j \circ r \sim \operatorname{id}`
({forward}`TauCeti.isEmpty_homotopy_pointTransferCandidate_hom_inv_circle`,
{forward}`TauCeti.isEmpty_homotopy_pointTransferCandidate_inv_hom_circle`).

## Main results

* {forward}`TauCeti.isEmpty_homotopy_pointTransferCandidate_hom_inv_circle`,
  {forward}`TauCeti.isEmpty_homotopy_pointTransferCandidate_inv_hom_circle`: for integral singular
  chains ({lean}`ModuleCat.of ℤ ℤ`), no chain map on {name}`PUnit` makes
  {name (full := TauCeti.pointTransferCandidate)}`pointTransferCandidate` a left or right homotopy
  inverse of the smooth-chain inclusion on {name}`Circle`.
-/

public section

noncomputable section

open CategoryTheory
open scoped Manifold

namespace TauCeti

/-- *Failure of $`r_* \gg s \gg j_*` without $`j \circ r \sim \operatorname{id}_M` on {name}`Circle`
with $`\mathbb{Z}` coefficients (left inverse).* For integral singular chains
({lean}`ModuleCat.of ℤ ℤ`), on {name}`Circle`, for any point {lean}`c` and any chain map {lean}`s`
on {name}`PUnit`, the point-retract candidate $`r_* \gg s \gg j_*` is not a left chain homotopy
inverse of the smooth-chain inclusion. -/
theorem isEmpty_homotopy_pointTransferCandidate_hom_inv_circle (c : Circle)
    (s : ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).chainComplex (ModuleCat.of ℤ ℤ)) ⟶
      ((smoothSingularSubcomplex 𝓘(ℝ, PUnit.{1}) PUnit.{1} : SSet).chainComplex
        (ModuleCat.of ℤ ℤ))) :
    IsEmpty (Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplex (𝓡 1) Circle).ι (ModuleCat.of ℤ ℤ) ≫
        pointTransferCandidate (I := 𝓡 1) c (ModuleCat.of ℤ ℤ) s) (𝟙 _)) :=
  isEmpty_homotopy_pointTransferCandidate_hom_inv c (ModuleCat.of ℤ ℤ) s one_ne_zero fun hZ ↦
    homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero (hZ.eq_of_src _ _)

/-- *Failure of $`r_* \gg s \gg j_*` without $`j \circ r \sim \operatorname{id}_M` on {name}`Circle`
with $`\mathbb{Z}` coefficients (right inverse).* For integral singular chains
({lean}`ModuleCat.of ℤ ℤ`), on {name}`Circle`, for any point {lean}`c` and any chain map {lean}`s`
on {name}`PUnit`, the point-retract candidate $`r_* \gg s \gg j_*` is not a right chain homotopy
inverse of the smooth-chain inclusion. -/
theorem isEmpty_homotopy_pointTransferCandidate_inv_hom_circle (c : Circle)
    (s : ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).chainComplex (ModuleCat.of ℤ ℤ)) ⟶
      ((smoothSingularSubcomplex 𝓘(ℝ, PUnit.{1}) PUnit.{1} : SSet).chainComplex
        (ModuleCat.of ℤ ℤ))) :
    IsEmpty (Homotopy
      (pointTransferCandidate (I := 𝓡 1) c (ModuleCat.of ℤ ℤ) s ≫
        SSet.chainComplexMap (smoothSingularSubcomplex (𝓡 1) Circle).ι (ModuleCat.of ℤ ℤ))
      (𝟙 _)) :=
  isEmpty_homotopy_pointTransferCandidate_inv_hom c (ModuleCat.of ℤ ℤ) s one_ne_zero fun hZ ↦
    homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero (hZ.eq_of_tgt _ _)

end TauCeti
