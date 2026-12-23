/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Colon
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.MarkedIdeal.Basic
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import scripts.DocRoles

set_option doc.verso true

/-!
# Controlled transforms under base change, Cartier centres and cosupport

Let $`b : \operatorname{Bl}_P X \longrightarrow X` be the blowup of a scheme $`X` along an ideal
sheaf $`P`, with exceptional divisor $`E = P \mathcal{O}_{\mathrm{Bl}}`. For an ideal sheaf
$`I \le P^r`, the transform
$`\operatorname{blowupTransform}(P, I, r) = (I \mathcal{O}_{\mathrm{Bl}} : E^r)` is the unique ideal
sheaf $`I'` with $`I \mathcal{O}_{\mathrm{Bl}} = E^r \cdot I'`
({name (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_blowupToBase_eq_pow_mul_blowupTransform)}`IdealSheafData.comap_blowupToBase_eq_pow_mul_blowupTransform`).
When $`I` carries the mark $`r`, this is the _controlled transform_ of the marked ideal $`(I, r)` of
Bierstone and Milman, which keeps the mark $`r`. This file proves three properties of it.

* *Base change.* For any morphism $`g : X' \longrightarrow X`, the controlled transform of
  $`(I \mathcal{O}_{X'}, r)` in the blowup of $`X'` along $`P \mathcal{O}_{X'}` is the inverse image
  of the controlled transform of $`(I, r)` under the morphism of blowups
  $`\operatorname{Bl}_{P \mathcal{O}_{X'}} X' \longrightarrow \operatorname{Bl}_P X`
  ({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_blowupTransform_blowupMap)}`IdealSheafData.comap_blowupTransform_blowupMap`).
  No flatness is needed. For flat $`g` that morphism is the base change of $`b` along $`g`
  ({name (full := AlgebraicGeometry.Scheme.IdealSheafData.isPullback_blowupMap_of_flat)}`IdealSheafData.isPullback_blowupMap_of_flat`),
  so controlled transforms commute with flat base change, in particular with restriction to opens
  and with taking a product with the affine line.
* *Cartier centres.* If $`P` is an effective Cartier divisor, then $`b` is an isomorphism, and the
  controlled transform is still the inverse image of the colon $`(I : P^r)`
  ({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.blowupTransform_eq_comap_colon)}`IdealSheafData.IsEffectiveCartier.blowupTransform_eq_comap_colon`).
  Blowing up such a centre changes the space by an isomorphism, yet divides the marked ideal by $`r`
  copies of the centre: for $`I = (x^3)` and $`P = (x)` on the affine line, the transform of
  $`(I, 2)` is $`(x)`.
* *Cosupport.* Off the exceptional divisor the controlled transform has the stalk orders of $`I`
  ({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.stalkOrder_blowupTransform_of_notMem_support)}`IdealSheafData.stalkOrder_blowupTransform_of_notMem_support`).
  If $`I \le P^d`, every point of the centre lies in the cosupport of $`(I, d)`, so the cosupport at
  mark $`d` of the transform lies over the cosupport of $`(I, d)`
  ({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.cosupport_blowupTransform_subset)}`IdealSheafData.cosupport_blowupTransform_subset`).

## References

* Edward Bierstone and Pierre D. Milman, *Canonical desingularization in characteristic zero by
  blowing up the maximum strata of a local invariant*, Invent. Math. 128 (1997), 207–302,
  §4.1–4.5, pp. 241–242, and Lemma 5.1, p. 248.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X X' : Scheme.{u}}

/-- *Controlled transforms commute with base change.* If $`I \le P^r`, then for every morphism
$`g : X' \longrightarrow X` the transform of order {lean}`r` of $`I \mathcal{O}_{X'}` in the blowup
of {lean}`X'` along $`P \mathcal{O}_{X'}` is the inverse image of the transform of order {lean}`r`
of {lean}`I` under the morphism of blowups over {lean}`g`. -/
theorem comap_blowupTransform_blowupMap {P I : X.IdealSheafData} {r : ℕ} (h : I ≤ P ^ r)
    (g : X' ⟶ X) :
    (P.blowupTransform I r).comap (P.blowupMap g) =
      (P.comap g).blowupTransform (I.comap g) r := by
  have hle : I.comap P.blowupToBase ≤ P.comap P.blowupToBase ^ r := by
    rw [← comap_pow]
    exact comap_mono _ h
  have hE := TauCeti.isEffectiveCartier_pow (P.comap g).isEffectiveCartier_comap_blowupToBase r
  rw [← comap_comap_blowupMap, ← comap_pow] at hE
  rw [blowupTransform_def, comap_colon _ _
    (TauCeti.isEffectiveCartier_pow P.isEffectiveCartier_comap_blowupToBase r).locallyPrincipal
    hle _ hE, comap_pow, comap_comap_blowupMap, comap_comap_blowupMap, blowupTransform_def]

/-- *Controlled transforms along Cartier centres.* If {lean}`P` is an effective Cartier divisor, the
blowup along {lean}`P` is an isomorphism, and the transform of order {lean}`r` of {lean}`I` is the
inverse image of the colon $`(I : P^r)`. -/
theorem IsEffectiveCartier.blowupTransform_eq_comap_colon {P : X.IdealSheafData}
    (hP : P.IsEffectiveCartier) (I : X.IdealSheafData) (r : ℕ) :
    P.blowupTransform I r = (I.colon (P ^ r)).comap P.blowupToBase := by
  have := hP.isIso_blowupToBase
  rw [comap_colon_of_isOpenImmersion _ _ (TauCeti.isEffectiveCartier_pow hP r).fg_ideal,
    comap_pow, blowupTransform_def]

/-- *Off the exceptional divisor, the transform has the stalk orders of {lean}`I`.* At a point
{lean}`z` of the blowup along {lean}`P` whose image lies outside the support of {lean}`P`, the
transform of {lean}`I` has the stalk order of {lean}`I` at the image of {lean}`z`. -/
theorem stalkOrder_blowupTransform_of_notMem_support (P I : X.IdealSheafData) (r : ℕ)
    {z : P.blowup} (hz : P.blowupToBase z ∉ P.support) :
    (P.blowupTransform I r).stalkOrder z = I.stalkOrder (P.blowupToBase z) := by
  have : IsIso (P.blowupToBase.stalkMap z) :=
    P.blowupToBase.isIso_stalkMap_of_mem_isoLocus
      ((P.blowupToBase.le_isoLocus_iff (U := P.support.compl)).mpr inferInstance hz)
  rw [stalkOrder_def, stalkIdeal_blowupTransform_of_notMem_support P I r hz, ← stalkIdeal_comap,
    ← stalkOrder_def, stalkOrder_comap_of_isIso_stalkMap]

/-- *The cosupport of a controlled transform lies over the cosupport.* If $`I \le P^d`, then for
every order {lean}`r`, every point of the blowup along {lean}`P` at which the transform of order
{lean}`r` of {lean}`I` has order at least {lean}`d` maps to a point at which {lean}`I` has order at
least {lean}`d`. -/
theorem cosupport_blowupTransform_subset {P I : X.IdealSheafData} {d : ℕ} (h : I ≤ P ^ d)
    (r : ℕ) : (P.blowupTransform I r).cosupport d ⊆ P.blowupToBase ⁻¹' I.cosupport d := by
  intro z hz
  by_cases hzP : P.blowupToBase z ∈ P.support
  · exact support_subset_cosupport_of_le_pow h hzP
  · rw [Set.mem_preimage, mem_cosupport_iff,
      ← stalkOrder_blowupTransform_of_notMem_support P I r hzP]
    exact (mem_cosupport_iff _ _ _).mp hz

end AlgebraicGeometry.Scheme.IdealSheafData
