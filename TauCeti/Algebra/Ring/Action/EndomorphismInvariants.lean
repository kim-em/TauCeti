/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Subobjects
public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.Algebra.Ring.Action.Invariant
import scripts.DocRoles

set_option doc.verso true

/-!
# Group-invariant subrings under a range-factoring endomorphism

Let $`\iota \colon R \to S` be an injective $`G`-equivariant ring homomorphism intertwined with ring
endomorphisms $`\varphi_R \colon R \to R` and $`\varphi_S \colon S \to S`
($`\varphi_S \circ \iota = \iota \circ \varphi_R`) such that $`\varphi_S` is injective,
$`G`-equivariant, and satisfies
$`\operatorname{range}(\varphi_S) \subseteq \operatorname{range}(\iota)` (for example, the inclusion
$`\iota \colon B_{\mathrm{cris}} \to B_{\mathrm{max}}` of Fontaine's and Colmez's $`p`-adic period
rings intertwined with Frobenius, where
$`\varphi(B_{\mathrm{max}}) \subseteq \iota(B_{\mathrm{cris}})`).

Whenever $`\varphi_R` maps {name}`FixedPoints.subring` of $`R` and $`G` surjectively onto itself
(for instance, the Witt-vector Frobenius automorphism on $`K_0 = B_{\mathrm{cris}}^{G_K}`),
{forward}`RingHom.map_fixedPoints_subring_eq_of_range_subset` identifies {name}`FixedPoints.subring`
of $`S` and $`G` with the image under $`\iota` (via {name}`Subring.map`) of
{name}`FixedPoints.subring` of $`R` and $`G`, yielding the canonical ring isomorphism
{forward}`RingHom.fixedPointsSubringEquivOfRangeSubset` from {name}`FixedPoints.subring` of $`R` and
$`G` to {name}`FixedPoints.subring` of $`S` and $`G`.

## Main definitions

* {forward}`RingHom.fixedPointsSubringEquivOfRangeSubset`: the canonical ring isomorphism
  $`R^G \simeq_{+*} S^G`, where $`R^G` and $`S^G` denote {name}`FixedPoints.subring` of $`R` and of
  $`S` under $`G`.

## Main results

* {forward}`RingHom.map_fixedPoints_subring_eq_of_range_subset`: $`\iota(R^G) = S^G` (image under
  {name}`Subring.map`), where $`R^G` and $`S^G` denote {name}`FixedPoints.subring` of $`R` and of
  $`S` under $`G`.

## References

* J.-M. Fontaine, _Le corps des périodes $`p`-adiques_, Astérisque 223 (1994).
* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  148 (1998), §III.
* X. Caruso, _An introduction to $`p`-adic period rings_, arXiv:1908.08424 (2019).
-/

public section

namespace RingHom

variable {G R S : Type*} [Monoid G] [Ring R] [Ring S] [MulSemiringAction G R]
  [MulSemiringAction G S]

/-- If {lean}`ι : R →+* S` is injective and {lean}`G`-equivariant, {lean}`φS : S →+* S` is
injective, {lean}`G`-equivariant, intertwines {lean}`φR` via {lean}`φS.comp ι = ι.comp φR` with
{lean}`Set.range φS ⊆ Set.range ι`, and {lean}`φR` maps {lean}`FixedPoints.subring R G` surjectively
onto itself, then {lean}`FixedPoints.subring S G` equals the image of
{lean}`FixedPoints.subring R G` under {lean}`ι`. -/
theorem map_fixedPoints_subring_eq_of_range_subset (ι : R →+* S) (hι : Function.Injective ι)
    (hι_smul : ∀ (g : G) (r : R), ι (g • r) = g • ι r)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hφS_inj : Function.Injective φS) (hφS_smul : ∀ (g : G) (s : S), φS (g • s) = g • φS s)
    (hrange : Set.range φS ⊆ Set.range ι)
    (hsurj : Set.SurjOn φR (FixedPoints.subring R G) (FixedPoints.subring R G)) :
    (FixedPoints.subring R G).map ι = FixedPoints.subring S G := by
  ext s
  simp only [Subring.mem_map, FixedPoints.mem_subring]
  constructor
  · rintro ⟨r, hr, rfl⟩ g
    rw [← hι_smul, hr g]
  · intro hs
    obtain ⟨r, hr⟩ := hrange ⟨s, rfl⟩
    have hrG : r ∈ FixedPoints.subring R G := fun g ↦
      hι (by rw [hι_smul, hr, ← hφS_smul, hs g])
    obtain ⟨y, hyG, hy⟩ := hsurj hrG
    refine ⟨y, hyG, hφS_inj ?_⟩
    simpa [hy, hr] using RingHom.congr_fun hcomm y

/-- The canonical ring isomorphism {lean}`FixedPoints.subring R G ≃+* FixedPoints.subring S G`
induced by {lean}`ι` when a {lean}`G`-equivariant injective endomorphism {lean}`φS` factors through
{lean}`ι` and {lean}`φR` is surjective on {lean}`FixedPoints.subring R G`. -/
noncomputable def fixedPointsSubringEquivOfRangeSubset (ι : R →+* S) (hι : Function.Injective ι)
    (hι_smul : ∀ (g : G) (r : R), ι (g • r) = g • ι r)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hφS_inj : Function.Injective φS) (hφS_smul : ∀ (g : G) (s : S), φS (g • s) = g • φS s)
    (hrange : Set.range φS ⊆ Set.range ι)
    (hsurj : Set.SurjOn φR (FixedPoints.subring R G) (FixedPoints.subring R G)) :
    FixedPoints.subring R G ≃+* FixedPoints.subring S G :=
  (Subring.equivMapOfInjective (FixedPoints.subring R G) ι hι).trans
    (RingEquiv.subringCongr
      (ι.map_fixedPoints_subring_eq_of_range_subset hι hι_smul hcomm hφS_inj hφS_smul hrange hsurj))

/-- Coercing the image of {lean}`x` under
{name}`RingHom.fixedPointsSubringEquivOfRangeSubset`
to {lean}`S` gives {lean}`ι x`. -/
@[simp]
theorem coe_fixedPointsSubringEquivOfRangeSubset_apply (ι : R →+* S) (hι : Function.Injective ι)
    (hι_smul : ∀ (g : G) (r : R), ι (g • r) = g • ι r)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hφS_inj : Function.Injective φS) (hφS_smul : ∀ (g : G) (s : S), φS (g • s) = g • φS s)
    (hrange : Set.range φS ⊆ Set.range ι)
    (hsurj : Set.SurjOn φR (FixedPoints.subring R G) (FixedPoints.subring R G))
    (x : FixedPoints.subring R G) :
    (ι.fixedPointsSubringEquivOfRangeSubset hι hι_smul hcomm hφS_inj hφS_smul hrange hsurj x :
      S) = ι x := by
  rfl

/-- Applying {lean}`ι` to the inverse of
{name}`RingHom.fixedPointsSubringEquivOfRangeSubset`
recovers the element of {lean}`S`. -/
@[simp]
theorem map_fixedPointsSubringEquivOfRangeSubset_symm_apply (ι : R →+* S)
    (hι : Function.Injective ι) (hι_smul : ∀ (g : G) (r : R), ι (g • r) = g • ι r)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hφS_inj : Function.Injective φS) (hφS_smul : ∀ (g : G) (s : S), φS (g • s) = g • φS s)
    (hrange : Set.range φS ⊆ Set.range ι)
    (hsurj : Set.SurjOn φR (FixedPoints.subring R G) (FixedPoints.subring R G))
    (y : FixedPoints.subring S G) :
    ι ((ι.fixedPointsSubringEquivOfRangeSubset hι hι_smul hcomm hφS_inj hφS_smul hrange
      hsurj).symm y) = y := by
  rw [← ι.coe_fixedPointsSubringEquivOfRangeSubset_apply hι hι_smul hcomm hφS_inj hφS_smul
      hrange hsurj, RingEquiv.apply_symm_apply]

end RingHom
