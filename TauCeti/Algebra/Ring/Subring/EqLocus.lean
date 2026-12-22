/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Endomorphism-fixed subrings under a range-factoring endomorphism

Let $`\iota : R \to S` and $`\psi : S \to R` be ring homomorphisms factoring two ring endomorphisms
as $`\varphi_S = \iota \circ \psi` and $`\varphi_R = \psi \circ \iota` (for example, the comparison
map $`\iota : B_{\mathrm{cris}} \to B_{\max}` and Frobenius factorization
$`\psi : B_{\max} \to B_{\mathrm{cris}}` of Fontaine's and Colmez's $`p`-adic period rings). Then
$`\iota` and $`\psi` restrict to inverse ring isomorphisms
$`\operatorname{eqLocus}(\varphi_R, \operatorname{id}_R) \simeq_{+*} \operatorname{eqLocus}(\varphi_S, \operatorname{id}_S)`
({forward}`RingHom.eqLocusIdEquivOfFactor`) and identify
$`\iota(\operatorname{eqLocus}(\varphi_R, \operatorname{id}_R)) = \operatorname{eqLocus}(\varphi_S, \operatorname{id}_S)`
({forward}`RingHom.map_eqLocus_id_eq_of_factor`), with no injectivity hypothesis on $`\iota`.

As a consequence, when $`\iota : R \to S` is injective, intertwines $`\varphi_R` and $`\varphi_S`
($`\varphi_S \circ \iota = \iota \circ \varphi_R`), and satisfies
$`\operatorname{range}(\varphi_S) \subseteq \operatorname{range}(\iota)`, lifting $`\varphi_S`
through $`\iota` produces such a factorization $`\psi`, yielding
{forward}`RingHom.map_eqLocus_id_eq_of_range_subset` and
{forward}`RingHom.eqLocusIdEquivOfRangeSubset`.

## Main definitions

* {forward}`RingHom.eqLocusIdEquivOfFactor`: the canonical ring isomorphism
  $`\operatorname{eqLocus}(\varphi_R, \operatorname{id}_R) \simeq_{+*} \operatorname{eqLocus}(\varphi_S, \operatorname{id}_S)`
  from $`\iota \circ \psi = \varphi_S` and $`\psi \circ \iota = \varphi_R`.
* {forward}`RingHom.eqLocusIdEquivOfRangeSubset`: the canonical ring isomorphism
  $`\operatorname{eqLocus}(\varphi_R, \operatorname{id}_R) \simeq_{+*} \operatorname{eqLocus}(\varphi_S, \operatorname{id}_S)`
  from an injective $`\iota` with
  $`\operatorname{range}(\varphi_S) \subseteq \operatorname{range}(\iota)`.

## Main results

* {forward}`RingHom.coe_eqLocusIdEquivOfFactor_apply`,
  {forward}`RingHom.coe_eqLocusIdEquivOfFactor_symm_apply`: coercion of
  {forward (full := RingHom.eqLocusIdEquivOfFactor)}`eqLocusIdEquivOfFactor` and its inverse to $`S`
  and $`R`.
* {forward}`RingHom.map_eqLocus_id_eq_of_factor`:
  $`\iota(\operatorname{eqLocus}(\varphi_R, \operatorname{id}_R)) = \operatorname{eqLocus}(\varphi_S, \operatorname{id}_S)`
  from $`\iota \circ \psi = \varphi_S` and $`\psi \circ \iota = \varphi_R`.
* {forward}`RingHom.map_eqLocus_id_eq_of_range_subset`,
  {forward}`RingHom.coe_eqLocusIdEquivOfRangeSubset_apply`,
  {forward}`RingHom.map_eqLocusIdEquivOfRangeSubset_symm_apply`: the range-inclusion specialization
  derived from {forward (full := RingHom.eqLocusIdEquivOfFactor)}`eqLocusIdEquivOfFactor`.

## References

* J.-M. Fontaine, _Le corps des périodes $`p`-adiques_, Astérisque 223 (1994).
* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  148 (1998), §III.
* X. Caruso, _An introduction to $`p`-adic period rings_, arXiv:1908.08424 (2019).
-/

public section

namespace RingHom

variable {R S : Type*} [Ring R] [Ring S]

/-- If {lean}`ι : R →+* S` and {lean}`ψ : S →+* R` factor two ring endomorphisms as
{lean}`φS = ι.comp ψ` and {lean}`φR = ψ.comp ι`, then {lean}`ι` and {lean}`ψ` restrict to inverse
ring isomorphisms between the fixed subrings {lean}`φR.eqLocus (RingHom.id R)` and
{lean}`φS.eqLocus (RingHom.id S)`. No injectivity hypothesis is needed. -/
def eqLocusIdEquivOfFactor (ι : R →+* S) (ψ : S →+* R)
    {φR : R →+* R} {φS : S →+* S} (hιψ : ι.comp ψ = φS) (hψι : ψ.comp ι = φR) :
    RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S) where
  toFun y := ⟨ι y, by
    have hy : ψ (ι y) = y := by simpa [← hψι] using y.property
    simpa [← hιψ] using congrArg ι hy⟩
  invFun x := ⟨ψ x, by
    have hx : ι (ψ x) = x := by simpa [← hιψ] using x.property
    simpa [← hψι] using congrArg ψ hx⟩
  left_inv y := Subtype.ext (by simpa [← hψι] using y.property)
  right_inv x := Subtype.ext (by simpa [← hιψ] using x.property)
  map_mul' _ _ := Subtype.ext (map_mul ι _ _)
  map_add' _ _ := Subtype.ext (map_add ι _ _)

/-- Coercion of {lean}`ι.eqLocusIdEquivOfFactor ψ hιψ hψι y` to {lean}`S` is {lean}`ι y`. -/
@[simp]
theorem coe_eqLocusIdEquivOfFactor_apply (ι : R →+* S) (ψ : S →+* R)
    {φR : R →+* R} {φS : S →+* S} (hιψ : ι.comp ψ = φS) (hψι : ψ.comp ι = φR)
    (y : RingHom.eqLocus φR (.id R)) :
    (ι.eqLocusIdEquivOfFactor ψ hιψ hψι y : S) = ι y := by
  simp [eqLocusIdEquivOfFactor]

/-- Coercion of {lean}`(ι.eqLocusIdEquivOfFactor ψ hιψ hψι).symm x` to {lean}`R` is {lean}`ψ x`. -/
@[simp]
theorem coe_eqLocusIdEquivOfFactor_symm_apply (ι : R →+* S) (ψ : S →+* R)
    {φR : R →+* R} {φS : S →+* S} (hιψ : ι.comp ψ = φS) (hψι : ψ.comp ι = φR)
    (x : RingHom.eqLocus φS (.id S)) :
    ((ι.eqLocusIdEquivOfFactor ψ hιψ hψι).symm x : R) = ψ x := by
  simp [eqLocusIdEquivOfFactor]

/-- Under {lean}`ι.comp ψ = φS` and {lean}`ψ.comp ι = φR`, the image of
{lean}`φR.eqLocus (RingHom.id R)` under {lean}`ι` equals {lean}`φS.eqLocus (RingHom.id S)`. -/
theorem map_eqLocus_id_eq_of_factor (ι : R →+* S) (ψ : S →+* R)
    {φR : R →+* R} {φS : S →+* S} (hιψ : ι.comp ψ = φS) (hψι : ψ.comp ι = φR) :
    (RingHom.eqLocus φR (.id R)).map ι = RingHom.eqLocus φS (.id S) := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact (ι.eqLocusIdEquivOfFactor ψ hιψ hψι ⟨y, hy⟩).property
  · exact ⟨_, ((ι.eqLocusIdEquivOfFactor ψ hιψ hψι).symm ⟨x, hx⟩).property,
      congrArg Subtype.val ((ι.eqLocusIdEquivOfFactor ψ hιψ hψι).apply_symm_apply ⟨x, hx⟩)⟩

private noncomputable def factorOfRangeSubset (ι : R →+* S) (hι : Function.Injective ι)
    {φS : S →+* S} (hrange : Set.range φS ⊆ Set.range ι) : S →+* R :=
  (RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun _ _ h ↦ hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩).symm.toRingHom.comp
    (φS.codRestrict ι.range fun s ↦ hrange ⟨s, rfl⟩)

private theorem comp_factorOfRangeSubset (ι : R →+* S) (hι : Function.Injective ι)
    {φS : S →+* S} (hrange : Set.range φS ⊆ Set.range ι) :
    ι.comp (ι.factorOfRangeSubset hι hrange) = φS :=
  RingHom.ext fun s ↦ congrArg Subtype.val <|
    (RingEquiv.ofBijective ι.rangeRestrict
      ⟨fun _ _ h ↦ hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩).apply_symm_apply
      (φS.codRestrict ι.range (fun s ↦ hrange ⟨s, rfl⟩) s)

private theorem factorOfRangeSubset_comp (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) :
    (ι.factorOfRangeSubset hι hrange).comp ι = φR :=
  RingHom.ext fun r ↦ hι <|
    (RingHom.congr_fun (ι.comp_factorOfRangeSubset hι hrange) (ι r)).trans
      (RingHom.congr_fun hcomm r)

/-- If {lean}`ι : R →+* S` is injective, intertwines {lean}`φR : R →+* R` with {lean}`φS : S →+* S`,
and satisfies {lean}`Set.range φS ⊆ Set.range ι`, then the {lean}`φS`-fixed subring of {lean}`S`
equals the image under {lean}`ι` of the {lean}`φR`-fixed subring of {lean}`R`. -/
theorem map_eqLocus_id_eq_of_range_subset (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) :
    (RingHom.eqLocus φR (.id R)).map ι = RingHom.eqLocus φS (.id S) :=
  ι.map_eqLocus_id_eq_of_factor (ι.factorOfRangeSubset hι hrange)
    (ι.comp_factorOfRangeSubset hι hrange) (ι.factorOfRangeSubset_comp hι hcomm hrange)

/-- The canonical ring isomorphism {lean}`RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S)`
induced by an injective {lean}`ι : R →+* S` intertwining {lean}`φR` and {lean}`φS` with
{lean}`Set.range φS ⊆ Set.range ι`. -/
noncomputable def eqLocusIdEquivOfRangeSubset (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) :
    RingHom.eqLocus φR (.id R) ≃+* RingHom.eqLocus φS (.id S) :=
  ι.eqLocusIdEquivOfFactor (ι.factorOfRangeSubset hι hrange)
    (ι.comp_factorOfRangeSubset hι hrange) (ι.factorOfRangeSubset_comp hι hcomm hrange)

/-- Coercing {lean}`ι.eqLocusIdEquivOfRangeSubset hι hcomm hrange x` to {lean}`S` gives {lean}`ι x`.
-/
@[simp]
theorem coe_eqLocusIdEquivOfRangeSubset_apply (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) (x : RingHom.eqLocus φR (.id R)) :
    (ι.eqLocusIdEquivOfRangeSubset hι hcomm hrange x : S) = ι x :=
  ι.coe_eqLocusIdEquivOfFactor_apply _ _ _ x

/-- Applying {lean}`ι` to the inverse of {lean}`ι.eqLocusIdEquivOfRangeSubset` recovers the element
of {lean}`S`. -/
@[simp]
theorem map_eqLocusIdEquivOfRangeSubset_symm_apply (ι : R →+* S) (hι : Function.Injective ι)
    {φR : R →+* R} {φS : S →+* S} (hcomm : φS.comp ι = ι.comp φR)
    (hrange : Set.range φS ⊆ Set.range ι) (y : RingHom.eqLocus φS (.id S)) :
    ι ((ι.eqLocusIdEquivOfRangeSubset hι hcomm hrange).symm y) = y := by
  rw [← ι.coe_eqLocusIdEquivOfRangeSubset_apply hι hcomm hrange, RingEquiv.apply_symm_apply]

end RingHom
